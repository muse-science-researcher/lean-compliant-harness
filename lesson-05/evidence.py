"""Lesson 5 computational evidence (not proof).

S = {a+b+a*b : a>=1, b>=1}.  Note a+b+a*b+1 = (a+1)(b+1),
so n in S iff n+1 composite (conjecture 1, to be judged in Lean).
Evidence here only counts finite ranges; it cannot settle density.
"""
import math

def sieve(n):
    is_p = [True]*(n+1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(n**0.5)+1):
        if is_p[i]:
            step = i
            start = i*i
            is_p[start:n+1:step] = [False]*(((n - start)//step)+1)
    return is_p

def in_S(n, is_p):
    m = n+1
    return m >= 4 and not is_p[m]  # m composite; m=1 (n=0) excluded

for N in [10, 100, 1000, 10000, 100000, 1000000]:
    is_p = sieve(N+2)
    comp = sum(1 for n in range(N+1) if not in_S(n, is_p))
    print(f"N={N:>8}  #complement(n<=N)={comp:>7}  ratio={comp/N:.5f}  "
          f"sqrt(N)={math.sqrt(N):.1f}  comp/sqrt(N)={comp/math.sqrt(N):.2f}")

# longest run of S within range, and first runs of length k
N = 200000
is_p = sieve(N+2)
best = cur = 0
first_run = {}
run_start = None
for n in range(N+1):
    if in_S(n, is_p):
        if cur == 0:
            run_start = n
        cur += 1
        best = max(best, cur)
        if cur not in first_run:
            first_run[cur] = run_start
    else:
        cur = 0
print(f"longest run of S in [0,{N}]: {best}")
print("first run start by length:", {k: first_run[k] for k in sorted(first_run) if k in (5,10,15,20,25,30)})
# factorial construction check for conjecture 3, small k
for k in range(1, 9):
    f = math.factorial(k+1)
    run = [f+1+j for j in range(k)]
    ok = all((v+1) % d == 0 and 2 <= d < v+1 for v in run for d in [ (v+1) - f ])
    print(f"k={k}: run start={f+1}, values+1 divisible by construction: {ok}")
