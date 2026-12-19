#!/usr/bin/env python3
"""差し戻し係 (bouncer): 札のない断定を機械的に差し戻す検査スクリプト。

レッスン13。外部レビュー（Claude）の指摘「札を付けるかどうかがAI任せ」
への応答。契約 v2 の規律「機械検証か状態ラベルなしに『成り立つ』と言わない」
を、書き手の自制ではなく機械検査で強制する試み。

使い方:
    python3 bouncer.py REPORT.md [--dir LESSON_DIR] [--json] [--no-lean]

検査は三つ:
1. ラベル被覆検査
   散文中の断定文について、同じブロック（段落または箇条書き項目）内に
   状態ラベル等が含まれていなければ「札のない断定」として差し戻す。
   対象外: 見出し、表、コードブロック、引用（>）、水平線。
   判断の理由: 見出しと表は構造であり主張の置き場所ではない。コードは
   Lean 監査の担当。引用は他者の主張の提示であり、引用者自身の断定とは
   限らない（ただし引用への同意は検出できない。これは限界として明記する）。
2. Lean 監査 (--dir 指定時)
   ディレクトリ内の .lean を lean コマンドで実際にコンパイルする。
   ファイル名に Attempt を含むものは「意図的に失敗する試行」として区別し、
   失敗を差し戻しにしない（成功したらむしろ警告する）。
   sorry の出現数を数え（コメント内は除く）、#print axioms の有無を確認し、
   報告中の sorry 合計申告と食い違えば差し戻す。
3. 台帳整合性
   DEBT とラベルされた節に「何を負うか」の記述（負う／負債／sorry が負うもの）
   が近傍（同じ節内）になければ差し戻す。

終了コード: 差し戻しが1件でもあれば 1、なければ 0。

標準ライブラリのみ。lean が PATH にない場合は ~/.elan/bin/lean を探す。
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys

LABELS = [
    "PROVED", "REFUTED", "DEBT", "INDEPENDENT",
    "NOT-FORMALIZABLE-AS-STATED", "未検証", "残差", "予測",
]

# 断定文の判定ヒューリスティクス。
# 文末（句点・括弧・引用符を除いた末尾）がこれらのいずれかで終わる、
# または文中に強い断定句を含む場合に「断定文」とみなす。
ASSERTIVE_ENDINGS = [
    "である", "ではない", "であった", "されている", "されていた",
    "された", "している", "していた", "成り立つ", "成り立たない",
    "正しい", "誤りである", "偽である", "真である", "存在する",
    "存在しない", "できる", "できない", "になる", "ならない",
    "であるため", "のためである", "に限る", "に限らない",
    "一致する", "一致しない", "含む", "含まない", "示す", "示した",
    "分かる", "分かった", "言える", "言えない", "必要である",
    "十分である", "同値である", "等しい", "等しくない",
]
ASSERTIVE_PHRASES = [
    "正しい性質", "既に否定", "既に証明", "証明されている",
    "知られている", "全的中", "であることが分かる", "ことが証明",
    "反例がある", "反例はない", "成り立つことが",
]
# 疑問・依頼・手続きの文は断定とみなさない
NON_ASSERTIVE_ENDINGS = ["か", "ください", "すること", "しよう", "たい", "べきか"]


def find_lean():
    p = shutil.which("lean")
    if p:
        return p
    cand = os.path.expanduser("~/.elan/bin/lean")
    return cand if os.path.exists(cand) else None


def split_blocks(text):
    """Markdown をブロック（段落／箇条書き項目）に分割する。

    返り値: [(開始行番号(1始まり), ブロック文字列), ...]
    見出し・表・コードブロック・引用・水平線は除外する。
    箇条書きは項目ごとに分け、継続行（インデントされた行）は
    直前の項目に含める。入れ子の箇条書きは独立したブロックになる。
    """
    lines = text.split("\n")
    blocks = []
    cur = []
    cur_start = None
    in_code = False

    def flush():
        nonlocal cur, cur_start
        if cur:
            blocks.append((cur_start, "\n".join(cur)))
        cur = []
        cur_start = None

    for i, line in enumerate(lines, 1):
        stripped = line.strip()
        if stripped.startswith("```"):
            flush()
            in_code = not in_code
            continue
        if in_code:
            continue
        if not stripped:
            flush()
            continue
        if stripped.startswith("#"):        # 見出し
            flush()
            continue
        if stripped.startswith("|"):        # 表
            flush()
            continue
        if stripped.startswith(">"):        # 引用
            flush()
            continue
        if re.fullmatch(r"(-{3,}|\*{3,}|_{3,})", stripped):  # 水平線
            flush()
            continue
        is_item = bool(re.match(r"^\s*([-*+]|\d+[.)])\s+", line))
        if is_item:
            flush()
            cur = [line]
            cur_start = i
        else:
            if cur_start is None:
                cur_start = i
            cur.append(line)
    flush()
    return blocks


def split_sentences(block):
    """ブロックを文に分割する。句点・感嘆符・疑問符で切る。"""
    flat = re.sub(r"\s+", " ", block).strip()
    # 箇条書き記号を除去
    flat = re.sub(r"^([-*+]|\d+[.)])\s+", "", flat)
    parts = re.split(r"(?<=[。！？])", flat)
    return [p.strip() for p in parts if p.strip()]


def is_assertive(sentence):
    s = sentence.rstrip("。！？」』）)\"' ")
    if not s:
        return False
    if sentence.rstrip().endswith(("？", "?")):
        return False
    for e in NON_ASSERTIVE_ENDINGS:
        if s.endswith(e):
            return False
    # 「〜です」「〜ます」は丁寧体一般に広すぎるため、断定句を含む場合のみ拾う
    if any(p in sentence for p in ASSERTIVE_PHRASES):
        return True
    return any(s.endswith(e) for e in ASSERTIVE_ENDINGS)


def has_label(block):
    return any(lab in block for lab in LABELS)


def check_label_coverage(text):
    bounces = []
    n_sent = 0
    n_assert = 0
    for start, block in split_blocks(text):
        labeled = has_label(block)
        for sent in split_sentences(block):
            n_sent += 1
            if is_assertive(sent):
                n_assert += 1
                if not labeled:
                    bounces.append({
                        "check": "label-coverage",
                        "line": start,
                        "sentence": sent,
                    })
    return bounces, {"sentences": n_sent, "assertive": n_assert}


def strip_lean_comments(src):
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def check_lean(lesson_dir, report_text, run_lean=True):
    bounces = []
    details = []
    lean = find_lean() if run_lean else None
    total_sorry = 0
    for name in sorted(os.listdir(lesson_dir)):
        if not name.endswith(".lean"):
            continue
        path = os.path.join(lesson_dir, name)
        src = open(path, encoding="utf-8").read()
        code = strip_lean_comments(src)
        n_sorry = len(re.findall(r"\bsorry\b", code))
        has_axioms = "#print axioms" in src
        is_attempt = "Attempt" in name
        if not is_attempt:
            total_sorry += n_sorry
        entry = {
            "file": name, "attempt": is_attempt, "sorry": n_sorry,
            "print_axioms": has_axioms, "compile": None,
        }
        if lean:
            try:
                r = subprocess.run(
                    [lean, path], capture_output=True, text=True, timeout=300,
                )
                entry["compile"] = "ok" if r.returncode == 0 else "fail"
                entry["stderr_head"] = r.stderr.strip().split("\n")[0][:200] \
                    if r.stderr.strip() else ""
            except subprocess.TimeoutExpired:
                entry["compile"] = "timeout"
            if is_attempt and entry["compile"] == "ok":
                bounces.append({
                    "check": "lean-audit", "file": name,
                    "sentence": "意図的失敗のはずの Attempt ファイルがコンパイル成功した"
                                "（未定義語の捕捉が空振りしている疑い）",
                })
            if not is_attempt and entry["compile"] in ("fail", "timeout"):
                bounces.append({
                    "check": "lean-audit", "file": name,
                    "sentence": f"コンパイル{entry['compile']}: "
                                f"{entry.get('stderr_head', '')}",
                })
        if not is_attempt and not has_axioms:
            bounces.append({
                "check": "lean-audit", "file": name,
                "sentence": "#print axioms がない（公理開示の欠落）",
            })
        details.append(entry)

    # 報告中の sorry 合計申告との照合
    declared = None
    m = re.search(r"sorry\s*(?:は|の)?合計\s*(\d+)\s*件", report_text)
    if m:
        declared = int(m.group(1))
    if declared is not None and declared != total_sorry:
        bounces.append({
            "check": "lean-audit",
            "sentence": f"sorry 合計の申告 {declared} 件と実数 {total_sorry} 件"
                        f"（Attempt 除く）が食い違う",
        })
    return bounces, {"files": details, "total_sorry": total_sorry,
                     "declared_sorry": declared, "lean": lean}


def check_ledger(text):
    """DEBT を含む節に「何を負うか」の記述があるか。"""
    bounces = []
    sections = re.split(r"(?m)^(#{1,6}\s+.*)$", text)
    # sections: [前文, 見出し, 本文, 見出し, 本文, ...]
    pairs = [("（冒頭）", sections[0])]
    for i in range(1, len(sections) - 1, 2):
        pairs.append((sections[i].strip(), sections[i + 1]))
    for title, body in pairs:
        # 表とコードブロックは台帳検査の対象外（まとめ表の DEBT 言及を
        # ラベル付けと誤認しないため）
        body = "\n".join(
            ln for ln in body.split("\n")
            if not ln.strip().startswith("|"))
        body = re.sub(r"```.*?```", "", body, flags=re.S)
        if "DEBT" not in body and "DEBT" not in title:
            continue
        # ラベル定義の列挙（契約の引用等）は対象外: 「DEBT —」形式のみの節
        if not re.search(r"負う|負債|sorry\s*が負", body):
            bounces.append({
                "check": "ledger", "section": title,
                "sentence": "DEBT とラベルされた節に「何を負うか」の記述がない",
            })
    return bounces


def main():
    ap = argparse.ArgumentParser(description="差し戻し係")
    ap.add_argument("report", help="報告ファイル (Markdown)")
    ap.add_argument("--dir", dest="lesson_dir", default=None,
                    help="レッスンディレクトリ（Lean 監査の対象）")
    ap.add_argument("--json", action="store_true", help="JSON で出力")
    ap.add_argument("--no-lean", action="store_true",
                    help="lean の実行を省略（sorry 数と開示のみ検査）")
    args = ap.parse_args()

    text = open(args.report, encoding="utf-8").read()
    bounces, stats = check_label_coverage(text)
    ledger_bounces = check_ledger(text)
    lean_info = None
    if args.lesson_dir:
        lean_bounces, lean_info = check_lean(
            args.lesson_dir, text, run_lean=not args.no_lean)
        bounces += lean_bounces
    bounces += ledger_bounces

    if args.json:
        print(json.dumps(
            {"report": args.report, "stats": stats, "lean": lean_info,
             "bounces": bounces},
            ensure_ascii=False, indent=1))
    else:
        print(f"== {args.report}")
        print(f"文 {stats['sentences']} / 断定文 {stats['assertive']} / "
              f"差し戻し {len(bounces)} 件")
        if lean_info:
            for f in lean_info["files"]:
                print(f"  {f['file']}: compile={f['compile']} "
                      f"sorry={f['sorry']} axioms={f['print_axioms']}"
                      f"{' (attempt)' if f['attempt'] else ''}")
            print(f"  sorry 合計 実数={lean_info['total_sorry']} "
                  f"申告={lean_info['declared_sorry']}")
        for b in bounces:
            loc = b.get("line") or b.get("file") or b.get("section") or ""
            print(f"[{b['check']}] {loc}: {b['sentence']}")
    sys.exit(1 if bounces else 0)


if __name__ == "__main__":
    main()
