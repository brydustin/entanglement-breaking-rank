"""Theorem 16 (GROWTH.md): two unital channels on M_4 whose operator systems agree for k <= 4 and differ for all k >= 5.
Exact arithmetic with the rotation (3/5, 4/5)."""
from fractions import Fraction as F
import itertools
def mul(A, B): return [[sum(A[i][k]*B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
def t(A): return [list(r) for r in zip(*A)]
def reduce(M):                                                    # reduced row echelon form of the span: a canonical basis
    M = [r[:] for r in M]; out = []
    for c in range(16):
        p = next((r for r in M if r[c] != 0), None)
        if p is None: continue
        M.remove(p); p = [x/p[c] for x in p]; M = [[x - r[c]*y for x, y in zip(r, p)] for r in M]; out = [[x - r[c]*y for x, y in zip(r, p)] for r in out] + [p]
    return sorted(out)
def systems(K, n):
    S = [[F(i == j) for i in range(4) for j in range(4)]]; res = []
    for _ in range(n):
        S = reduce([sum(mul(mul(t(A), [s[4*i:4*i+4] for i in range(4)]), B), []) for A in K for B in K for s in S]); res.append(S)
    return res
c, s = F(3, 5), F(4, 5); E = lambda *v: [F(x) for x in v]
Vt = [E(0, 0, 0, 1), [-s, c, 0, 0], [c, s, 0, 0], E(0, 0, 1, 0)]     # row i is V^* e_i
Wt = [[c, s, 0, 0], E(0, 0, 0, 1), E(0, 0, 1, 0), [-s, c, 0, 0]]
P = [[[F(i == j and i in I) for j in range(4)] for i in range(4)] for I in ((0, 3), (1, 2))]
if __name__ == "__main__":
    for U in (Vt, Wt): assert mul(U, t(U)) == [[F(i == j) for j in range(4)] for i in range(4)]
    A = systems([mul(Vt, p) for p in P], 9); B = systems([mul(Wt, p) for p in P], 9)       # V = matrix with rows V^* e_i (real case)
    print("dim S_k, first channel ", [len(x) for x in A]); print("dim S_k, second channel", [len(x) for x in B]); print("equal", [x == y for x, y in zip(A, B)])
    assert [x == y for x, y in zip(A, B)] == [True]*4 + [False]*5
