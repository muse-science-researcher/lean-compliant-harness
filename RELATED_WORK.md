# 関連研究：先行研究と本論文の差分

対象：`PAPER.md`「形式規律の外付け：Lean準拠ハーネスによるLLM出力の検証状態管理」

## 結論の要約

部品の多くには明確な先行研究がある。特に、確率的提案者と機械的検証者の分業、
自動形式化、形式文と意図の乖離、主張単位のラベリング、ニューロシンボリック統合、
エキスパートシステム批判は、本論文の新規性として主張できない。

相対的に差分が残るのは、個々の部品ではなく次の束である。

1. 証明・反証だけでなく、`DEBT`、`INDEPENDENT`、
   `NOT-FORMALIZABLE-AS-STATED` を含む検証状態を、主張ごとに保持し続けること。
2. `sorry` を単なる未完成箇所ではなく、継承・同値性・統合を追跡する
   「負債会計」の対象にすること。
3. 自然言語の主張を形式化する過程を「条件の復元＋補完」と捉え、
   証明可能な核と、定義係争・経験的前提・規範判断などの残差へ分解すること。
4. 定義ライブラリの蓄積と再利用を、整流器の改善指標として測ろうとすること。
5. 論文自体の主張にも同じ状態ラベルを適用し、未測定部分を明示すること。

ただし、これは現時点では「新しい理論」より「既存要素の組み合わせと運用規律、
および自己適用の実演」として位置づける方が正確である。アブレーションと
基盤を替えた実測がないため、基盤独立性や契約の上乗せ効果は未立証である。

---

## 1. LLMと形式証明系、自動形式化

### 何が既に言われているか

- LLMが候補を提案し、Leanなどのカーネルが受理・棄却する分業は、
  形式数学における標準的な構成である。証明は見つけるのが難しいが検査は容易であり、
  その非対称性を利用して、神経モデルに探索させ、カーネルに裁かせる。
- AlphaProofは、自動形式化された大量の問題とLean環境内の強化学習により、
  IMO 2024の非幾何問題3問を証明した。LeanDojo／ReProver、DeepSeek-Prover、
  Goedel-Proverなども、検索・前提選択・自己修正とLean検査を組み合わせている。
- 自動形式化は、自然言語の命題を検証可能な形式表現へ変換する課題として
  独立に研究されている。重要な区別として、文の自動形式化と証明の自動形式化がある。
- カーネルが保証するのは「証明が形式文を証明する」ことであり、
  「形式文が元の意図を表す」ことではない。この忠実性の隙間
  （faithfulness gap）は既に広く認識され、意味的等価性の評価指標や
  ベンチマークの修正も行われている。ProofNetのLean版には
  多数の形式化誤りが見つかり、修正版ProofNet#が作られている。
- 学習された検証器についても、CobbeらのGSM8K研究が、生成器とは別に
  検証器を訓練し、候補解を選別させることで性能が大きく伸びることを示している。
  ただし学習検証器は健全ではなく、誤った解を受理しうる点でLeanカーネルと異なる。

### 本論文との差分

**薄い部分：** 提案者／検証者の分業、Leanを門にすること、自動形式化、
形式文と意図の乖離への注意は新規ではない。本論文のC1
「信頼性は構造から来る」も、健全な検証器と被覆を前提すれば、
形式証明系の通常の理解の言い換えに近い。

**残る差分：** 先行研究の中心は、与えられた数学問題を証明できるか、
形式文が参照文と意味的に等価か、という性能評価である。本論文は、
証明に届かない主張も捨てず、反証・負債・独立・形式化不能として
状態を保持する運用を主題にしている。また、対象を数学の定理だけでなく、
会話・規範・経験的主張へ広げ、読みや定義ごとに分岐させる。
さらに、形式化の忠実性を単一スコアではなく、条件・前提・残差の分類として
主張ごとに残す点に差分がある。

ただし、その差分は現時点では設計と小規模レッスンによる実演であり、
大規模な自動形式化研究に対する性能上の優位を示すものではない。

### 出典

- Autoformalization in the Era of Large Language Models: A Survey  
  https://arxiv.org/html/2505.23486v1
- Olympiad-level formal mathematical reasoning with reinforcement learning  
  https://www.nature.com/articles/s41586-025-09833-y?error=cookies_not_supported&code=6d9a65e8-5922-4daa-92c1-e8375e49422e
- Reliable Evaluation and Benchmarks for Statement Autoformalization  
  https://arxiv.org/html/2406.07222v3
- Training Verifiers to Solve Math Word Problems  
  https://ar5iv.labs.arxiv.org/html/2110.14168
- Lecture 6 — Auto-formalization of mathematics with Lean  
  https://bnaskrecki.faculty.wmi.amu.edu.pl/vietnam2026/book/lectures/l6_autoformalization.html

---

## 2. 証明の負債、sorry管理、仮定の追跡

### 何が既に言われているか

- 技術的負債はWard Cunningham以来の比喩であり、形式検証の文脈でも
  「proof debt」「verification debt」という言い方は使われている。
  ただし今回確認できた用法の多くは、証明の保守、仕様とのずれ、
  ツールチェーン更新、検証されていないコードの蓄積を指しており、
  学術的に確立した単一概念とは言いにくい。
- Leanでは `sorry` が `sorryAx` として現れ、`#print axioms` により
  依存する公理を列挙できる。標準公理以外、特に `sorryAx` や独自公理が
  含まれれば、その定理は無条件には証明されていない。これはLean利用者の
  基本的な監査方法である。
- 証明依存関係を解析し、各証明義務がどの仕様・文・仮定に依存するかを
  求める研究もある。これにより、未検証の仮定の監査や、検証プロジェクトの
  進捗測定、次に取り組む箇所の誘導が可能になる。
- 形式検証はリスクを消すのではなく、仕様、モデル、信頼基盤へ移す、
  という指摘も既にある。証明が正しくても、仕様が意図と違えば主張は成立しない。

### 本論文との差分

**薄い部分：** `sorry` の検出、公理開示、仮定の依存追跡、前提を外に出すことは
既存の実務と研究に含まれる。本論文のC4は、その規律をLLM出力管理へ
明示的に持ち込んだものであり、概念自体の発明ではない。

**比較的厚い部分：** 本論文の負債会計は、未証明箇所を数えるだけでなく、
負債が含意を通って継承されること、新しい負債が古い負債と同値なら
返済が移転すること、それにより「前線が広がったのか、言い換えただけか」を
区別できることを中心に置いている。今回の調査範囲では、
LLMの主張管理において負債の同値性・統合を測定対象にした先行研究は
明確には見つからなかった。

ただし、これは「見つからなかった」のであって、新規性の証明ではない。
また、同値性の実効的な発見・決定手続きは未解決であり、
負債会計の実用性は小規模事例の範囲を超えて示されていない。

### 出典

- Proof Debt and Long-Term Proof Maintenance Economics  
  https://scixa.com/en/article/proof-debt-and-long-term-proof-maintenance-economics-the-design-logic
- AI Verification Debt: Why Cheap Proofs Move the Bottleneck to the Spec  
  https://karatelabs.io/blog/ai-verification-debt
- Using Proof Dependencies to Manage Verification Projects  
  https://arxivsignals.io/papers/2611.13250
- Lean in brief  
  https://hilbert6.org/tutorial/Lean-in-brief/
- A Proof Is Only as Good as Its Spec  
  https://federicocarrone.com/articles/formal-verification-moves-trust/

---

## 3. LLM出力の主張検証と事実性ラベリング

### 何が既に言われているか

- FActScoreは、長文生成を原子的な事実へ分解し、指定された知識源に
  支持される割合を測る。SAFEは、文を自己完結した事実へ書き換え、
  検索エージェントで各事実を支持／非支持と判定し、精度と再現率を組み合わせる。
- したがって、主張単位へ分解すること、各主張にラベルを付けること、
  代名詞や文脈依存を解消して自己完結化することは既存手法である。
- 抽象的論証フレームワークでは、議論に `in`（受理）、`out`（棄却）、
  `undec`（未決定）のラベルを与える意味論が1995年のDung以来研究されている。
  未決定状態を保持すること自体も新規ではない。

### 本論文との差分

**薄い部分：** 主張抽出、主張ごとのラベリング、文脈補完は先行研究と重なる。
特にSAFEの「自己完結した事実への書き換え」は、本論文の整流器における
条件補完と機能的に近い。整流器という名前や比喩に新規性を置くべきではない。

**残る差分：** FActScoreやSAFEのラベルは、主として外部知識源に対する
支持関係である。本論文のラベルは、形式系に対する検証状態であり、
証明・反証だけでなく、負債、独立性、形式化不能、定義係争を含む。
また、支持割合のような集約スコアへ潰さず、主張ごとに条件と残差を残す。
さらに、読みが割れる場合に単一ラベルへ要約せず分岐を保持する点は、
通常の事実性評価とは異なる。

一方で、本論文は事実性評価の精度、再現率、人手一致率などを測っておらず、
FActScore／SAFEの代替手法として主張できる段階ではない。

### 出典

- Atomic Claim Verification  
  https://frutik.github.io/awesome-search/Concepts/Atomic-Claim-Verification
- FActScore  
  https://aiwiki.ai/wiki/factscore
- Long-form Factuality in Large Language Models（NeurIPS資料）  
  https://neurips.cc/media/neurips-2024/Slides/96675.pdf
- Abstract Argumentation  
  https://lingenic.com/en/Knowledge_Base/Logic/Formal_Logical_Systems/Applications/Knowledge/Abstract_Argumentation

---

## 4. ニューロシンボリックAIと形式層・連続表現の接続

### 何が既に言われているか

- ニューロシンボリックAIは、連続表現を学ぶ神経モデルと、
  離散的・形式的な推論を組み合わせる大きな研究領域である。
  Kautzの分類では、記号系が神経部品を呼ぶ型、神経系と記号系が
  パイプラインで連携する型、記号知識を訓練へ埋め込む型、
  論理を微分可能にする型などが区別されている。
- Logic Tensor Networksは一階論理を微分可能な形で表し、
  DeepProbLogは確率論理プログラムに神経述語を組み込む。
  Semantic loss、SATNet、Logical Neural Networksなど、
  制約を損失や推論機構へ入れる方法も多数ある。
- したがって、「意味の勾配は連続層に、形式推論は記号層に」という
  二層の発想自体は、ニューロシンボリックAIの基本構図と重なる。

### 本論文との差分

**薄い部分：** 形式層と連続表現を分ける建築は新規ではない。
本論文の構成は、Kautz分類でいえば比較的疎結合な
神経系／記号系パイプラインに近く、微分可能な統合や共有埋め込みを
実装しているわけではない。界面の具体機構は、むしろ先行研究より未指定である。

**残る差分：** 本論文は、両者を深く統合することよりも、
形式層を薄い島として保ち、統合できない残差を名前付きで保持することを
規範として置いている。界面は埋め込みの共有ではなく、
主張、契約、定義ライブラリ、状態ラベルである。
これは統合の新機構というより、統合しきれない部分を嘘なく扱うための
運用上の立場である。

「意味に低次元構造がある」という前提も、本論文では経験的賭けとして
明示されているにすぎず、ニューロシンボリック研究に対する
新しい証拠にはなっていない。

### 出典

- Neuro-Symbolic Integration Methods  
  https://www.emergentmind.com/topics/neuro-symbolic-integration-methods
- Rule-Based Languages for Neurosymbolic AI  
  https://arxiv.org/pdf/2610.07313v1.pdf
- Neurosymbolic Learning and Reasoning  
  https://mlpapers.org/neurosymbolic-learning/
- Neuro-symbolic NLP: taxonomy, assessment, and directions  
  https://www.frontiersin.org/journals/artificial-intelligence/articles/10.3389/frai.2026.1797587/pdf

---

## 5. エキスパートシステムの限界とスケーリング

### 何が既に言われているか

- Feigenbaumの知識原理は、知的振る舞いの源泉が汎用推論法よりも
  領域知識にあると主張した。DENDRAL、MYCIN、XCONなどは、
  知識ベースと推論機構を分離する設計を広めた。
- その限界として、専門家の暗黙知を規則へ移す知識獲得ボトルネック、
  領域の縁で急に失敗する脆さ、規則同士の相互作用による保守困難、
  知識の変化への追随コストが古典的に指摘されている。
- Cycは常識知識を大規模に手作業で符号化する試みであり、
  数十年、多数の主張を蓄積しても、汎用知能への到達は示されなかった。
  一方でCycは、全体の無矛盾性を諦め、文脈やマイクロセオリーごとに
  局所的整合性を保つ設計も持っていた。

### 本論文との差分

**薄い部分：** エキスパートシステム批判そのものは古典的であり、
本論文のC8は新しい歴史的知見ではない。固定した規則数では
組合せ的対象への被覆率が小さくなるという形式化も、最悪ケースモデルでは
ほぼ定義から従う面があり、実世界のスケーリング法則を示したものではない。

**残る差分：** 本論文は、その批判をLLM時代の設計制約として再配置している。
すなわち、意味全体を規則で覆うのではなく、連続表現を持つLLMに意味の勾配を任せ、
形式層は検査可能な骨格だけに限定する。定義が係争する場合に分岐を保持する点は、
Cycの文脈分離とも遠く響き合うが、本論文では定義ライブラリと状態ラベルにより
主張単位で管理しようとしている。

ただし、定義ライブラリが大きくなるにつれて、知識獲得ボトルネックや
保守困難が再発しない保証はない。再利用率32%という一回の観測だけでは、
長期的なスケーリングは未立証である。

### 出典

- Expert Systems: Production Rules, Rete, MYCIN and XCON  
  https://www.perslis.com/expert-systems
- Knowledge acquisition bottleneck  
  https://webiano.digital/knowledge-base/artificial-intelligence/symbolic-ai-reasoning/knowledge-acquisition-bottleneck/
- CYC: Toward Programs with Common Sense  
  http://www.cs.toronto.edu/~jm/2507S/Readings/8.Cyc.pdf
- Cyc  
  https://yuxi.ml/cyc

---

## 6. ハーネスと基盤独立性

### 何が既に言われているか

- 近年は「Agent = Model + Harness」という言い方で、モデル外側の
  文脈構築、道具、権限、検証ゲート、状態、記録が信頼性を決めるという
  ハーネス工学の議論が広がっている。
- 検証をモデル自身の意見ではなく、テスト、型検査、スキーマなどの
  外部機構で行うことも、エージェント設計の標準的な考え方になりつつある。

### 本論文との差分

**薄い部分：** ハーネスを外付けすること、床を外側の規律が決めるという
標語は、現在のエージェント工学と重なる。基盤独立性も、
モデル交換可能な設計一般としては珍しくない。

**残る差分：** 本論文は、健全な門と被覆という条件の下で、
提案者の正確さが信頼性の含意に現れないこと、逆に被覆がなければ
古いモデルにも活躍の場がないことを、条件付き命題として切り分けている。
また、学習検証器ではなく健全なカーネルを門に置くため、
検証器を欺く問題の形が異なる。

しかし、実際に弱い基盤・古い基盤・異なる基盤で同じ契約を回した実測はない。
したがってC9は現時点では条件付きの設計命題であり、経験的主張としては未立証である。

### 出典

- AI Harness Engineering: A Runtime Substrate for Foundation-Model Software Agents  
  https://arxiv.org/pdf/2605.13357
- Harness architecture: the parts around the model  
  https://aimljourney.com/read/w14-harness-architecture

---

## 論文への位置づけ提案

関連研究節では、次のように書くのが正直である。

> 本稿の構成要素である提案者／検証者の分業、自動形式化、主張単位のラベリング、
> ニューロシンボリックな二層構造、エキスパートシステム批判には、それぞれ
> 明確な先行研究がある。本稿の差分は、それらを、証明に届かない主張も含めて
> 検証状態として保持する規律へ束ねた点にある。特に、sorryを負債として
> 継承・同値性・統合まで追跡すること、自然言語主張を証明可能な核と
> 名前付き残差へ分解すること、定義ライブラリの再利用を測ること、
> そして本稿自体へ同じラベル付けを適用することが、本稿の実演上の中心である。
> 契約の上乗せ効果と基盤独立性は、アブレーションと基盤交換実験により
> 今後測るべき未立証の主張である。

この位置づけなら、先行研究を過小評価せず、差分が薄い部分を薄いと認めたうえで、
論文の価値の置き場所を「部品の発明」ではなく「規律の束と自己適用の実演」に置ける。
