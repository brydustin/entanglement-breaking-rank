"""Theorem 13: the unital channel Phi(X) = V (e X e + (I-e) X (I-e)) V* on M_d has multiplicative index 2d-2. Exact check.
v_0..v_{d-2}, w is an orthonormal basis, e = v_0 v_0*, V* v_i = v_{i+1} for i < d-2, V* v_{d-2} = (3/5) v_0 + (4/5) w, V* w = -(4/5) v_0 + (3/5) w.
C_k is the commutant of S_k, i.e. the multiplicative domain of Phi^k.  dim C_k is computed as d^2 - rank of the commutator equations.
The rank modulo a prime is at most the true rank, and the dimensions predicted by the proof are an exact lower bound for dim C_k
(checked by exhibiting that many independent solutions), so agreement proves the values."""
from fractions import Fraction as F
P = (1 << 61) - 1
def mod(x): return x.numerator % P*pow(x.denominator, P-2, P) % P
def mul(A, B): return [[sum(a*b for a, b in zip(r, c)) for c in zip(*B)] for r in A]
def T(A): return [list(r) for r in zip(*A)]
def rank_mod(rows):
    piv = {}
    for r in rows:
        r = {i: x for i, x in enumerate(r) if x}
        while r:
            i = min(r)
            if i not in piv: inv = pow(r[i], P-2, P); piv[i] = {j: x*inv % P for j, x in r.items()}; break
            c = r[i]; q = piv[i]
            for j, x in q.items():
                y = (r.get(j, 0) - c*x) % P
                if y: r[j] = y
                else: r.pop(j, None)
    return len(piv)
def reduce_span(Ms):                                             # exact basis (over Q) of the span of matrices
    piv = {}; out = []
    for M in Ms:
        r = {i: x for i, x in enumerate(x for row in M for x in row) if x}
        while r:
            i = min(r)
            if i not in piv: c = r[i]; piv[i] = {j: x/c for j, x in r.items()}; out.append(M); break
            c = r[i]
            for j, x in piv[i].items():
                y = r.get(j, F(0)) - c*x
                if y: r[j] = y
                else: r.pop(j, None)
    return out
def run(d):
    I = [[F(i == j) for j in range(d)] for i in range(d)]; Vs = [[F(0)]*d for _ in range(d)]   # basis order v_0..v_{d-2}, w
    for i in range(d-2): Vs[i+1][i] = F(1)
    Vs[0][d-2], Vs[d-1][d-2], Vs[0][d-1], Vs[d-1][d-1] = F(3, 5), F(4, 5), F(-4, 5), F(3, 5)
    V = T(Vs); assert mul(V, Vs) == I
    e = [[F(i == j == 0) for j in range(d)] for i in range(d)]; f = [[F(i == j != 0) for j in range(d)] for i in range(d)]
    S = [I]; dims = []; sys = []
    for k in range(1, 2*d):
        S = reduce_span([mul(mul(D, mul(mul(Vs, X), V)), E) for X in S for D in (e, f) for E in (e, f)]); rows = []
        for X in S:                                              # [X, C] = 0 for the unknown C
            Y = [[mod(x) for x in r] for r in X]
            for i in range(d):
                for j in range(d):
                    r = [0]*(d*d)
                    for l in range(d): r[l*d + j] = (r[l*d + j] + Y[i][l]) % P; r[i*d + l] = (r[i*d + l] - Y[l][j]) % P
                    rows.append(r)
        blocks = [[i] for i in range(k)] + [list(range(k, d))] if k < d else [list(range(k-d+1)) + [d-1]] + [[i] for i in range(k-d+1, d-1)]
        sol = [[[F(i == a and j == b) for j in range(d)] for i in range(d)] for B in blocks[-1:] for a in B for b in B] + [[[F(i == j and i in B) for j in range(d)] for i in range(d)] for B in blocks[:-1]] if k < d else [[[F(i == j and i in B) for j in range(d)] for i in range(d)] for B in blocks]
        assert len(reduce_span(sol)) == len(sol) and all(mul(X, C) == mul(C, X) for X in S for C in sol)
        dims.append(d*d - rank_mod(rows)); assert dims[-1] == len(sol), (d, k, dims, len(sol)); sys.append(len(S))
    strict = [d*d] + dims; assert all(x > y for x, y in zip(strict, strict[1:2*d-1])) and dims[2*d-3:] == [1, 1]
    print(f"d={d}: dim C_k = {dims}, index {2*d-2}; dim S_k = {sys}", flush=True)
if __name__ == "__main__":
    import sys as s
    for d in range(2, int(s.argv[1]) + 1): run(d)
