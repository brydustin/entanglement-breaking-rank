"""Theorem 15 (GROWTH.md): unital classical channels on d = 3l + 2r - 1 symbols, M = r + 2, l >= (2r+1)M,
whose confusability graphs agree for k < Ml and differ at k = Ml. Checks the statement from the graphs, that both channels are
doubly stochastic, and the steps of the proof.   usage: unital_pair.py [dmax]"""
import sys
from fractions import Fraction as F
def bits(X):
    while X: b = X & -X; yield b.bit_length() - 1; X ^= b
def step(A, G):                                                   # G_{k+1} = A G_k A^T, rows as bitmasks
    d = len(A); pre = [0]*d
    for x in range(d):
        for y in bits(A[x]): pre[y] |= 1 << x
    out = []
    for x in range(d):
        n = q = 0
        for y in bits(A[x]): n |= G[y]
        for y in bits(n): q |= pre[y]
        out.append(q | 1 << x)
    return out
def first_difference(A, B, kmax):
    G = [1 << x for x in range(len(A))]
    for k in range(1, kmax + 1):
        H, K = step(A, G), step(B, G)
        if H != K: return k, [(x, y) for x in range(len(A)) for y in bits(H[x] ^ K[x]) if x < y]
        G = H
    return None, []
def pair(l, r):
    L = [l, l - 1, l + r] + [1]*r; S = [sum(L[:t]) for t in range(3 + r)]; E = [S[t] + L[t] - 1 for t in range(3 + r)]; d = sum(L)
    a, b, c = 0, 1, 2; u = [None] + list(range(3, 3 + r)); chain = {u[t]: u[t+1] for t in range(1, r)}
    p1 = {a: a, b: u[1], c: b, u[r]: c, **chain}; first = [p1] + [{**p1, a: u[t+1], u[t]: a} for t in range(1, r)]
    first += [{a: u[1], u[r]: a, c: b, b: c, **chain}, {a: u[1], u[r]: c, c: a, b: b, **chain}]; new = {a: c, u[r]: a, b: u[1], c: b, **chain}
    def channel(ps):                                              # average of permutations: last symbols -> first symbols
        W = {(S[t]+y, S[t]+y+1): F(1) for t in range(3 + r) for y in range(L[t]-1)}
        for p in ps:
            for e, s in p.items(): W[E[e], S[s]] = W.get((E[e], S[s]), 0) + F(1, len(ps))
        for y in range(d): assert sum(v for (q, _), v in W.items() if q == y) == 1 == sum(v for (_, q), v in W.items() if q == y)
        return [sum(1 << q for (p, q) in W if p == y) for y in range(d)]
    return channel(first), channel(first + [new]), S, E
def check(l, r):
    M = r + 2; T = M*l - 1; h = r*(M-1) + 1; A, B, S, E = pair(l, r); d = len(A); s, z, C0 = E[0], h - 1, S[2]; N = [S[0]] + S[3:]
    assert d == 3*l + 2*r - 1 and [y for y in range(d) if A[y] != B[y]] == [s] and B[s] == A[s] | 1 << C0 and set(bits(A[s])) == set(N)
    f, diff = first_difference(A, B, T + 3); assert f == M*l and (min(s, z), max(s, z)) in diff, (l, r, f)
    X = [[1 << y for y in range(d)]]
    for k in range(T):
        row = []
        for y in range(d):
            n = 0
            for q in bits(X[-1][y]): n |= A[q]
            row.append(n)
        X.append(row)
    XN = lambda k: [X[k][t] for t in N]; cover = {m*l+e for m in range(M+1) for e in range(r*m+1)}
    assert all(k in cover for k in range(1, T) if any(X[k][C0] >> t & 1 for t in S))                                       # Step 4
    assert all(any(n >> t & 1 for n in XN(k)) for k in cover if k <= T for t in (S[0], S[3]))                              # Step 3
    assert X[T][C0] & X[T][h] and A[z] == 1 << h and not any(n & X[k][h] for k in range(T+1) for n in XN(k))          # Step 5
    return d, f
if __name__ == "__main__":
    dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 125; r = 1; cases = 0
    while 3*(2*r+1)*(r+2) + 2*r - 1 <= dmax:
        for l in range((2*r+1)*(r+2), (dmax - 2*r + 1)//3 + 1):
            d, f = check(l, r); cases += 1; print(f"r={r} l={l}: d={d}, first difference {f} = {r+2}*{l}, f/d={f/d:.2f}", flush=True)
        r += 1
    print(cases, "cases, all steps hold")
