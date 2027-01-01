"""Unital channels with K = V span{e, I - e}, e of rank one (GROWTH.md, after Theorem 16).  Usage: phase_pair.py d g [i:mu ...] [flip=i,j,...]
v_0 is a unit vector in the range of e and v_i = (V^*)^i v_0. Given mu_i = <v_0, v_i> for 0 < i < d (here mu_g = 1/3 and optional further
values), V is determined up to one phase z. This program compares z = 1 and z = -1 in exact rational arithmetic,
or, if flip is given, V and RV, where R is -1 on the listed vectors v_i and 1 on the others.
Coordinates: an operator is the matrix x of sum x_ij |v_i><v_j|, so I is the inverse of the Gram matrix G."""
from fractions import Fraction as F
import sys
def inverse(A):
    n = len(A); M = [list(r) + [F(i == j) for j in range(n)] for i, r in enumerate(A)]; piv = []
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c] != 0); M[c], M[p] = M[p], M[c]; piv.append(M[c][c]); M[c] = [x/M[c][c] for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0: f = M[i][c]; M[i] = [x - f*y for x, y in zip(M[i], M[c])]
    return [r[n:] for r in M], piv
def mul(A, B): Bt = list(zip(*B)); return [[sum((x*y for x, y in zip(r, c) if x and y), F(0)) for c in Bt] for r in A]
def tr(A): return [list(r) for r in zip(*A)]
def reduce(M):                                                      # reduced row echelon form as {pivot: row}: a canonical basis of the span
    out = {}
    for r in M:
        r = list(r)
        for c, b in out.items():
            if r[c] != 0: f = r[c]; r = [x - f*y if y else x for x, y in zip(r, b)]
        c = next((i for i, x in enumerate(r) if x != 0), None)
        if c is None: continue
        p = r[c]; r = [x/p for x in r]
        for k, b in out.items():
            if b[c] != 0: f = b[c]; out[k] = [x - f*y if y else x for x, y in zip(b, r)]
        out[c] = r
    return dict(sorted(out.items()))
def channel(d, mu, z):                                              # C = matrix of V^* and E = matrix of e in the basis v_0, ..., v_{d-1}
    G = [[mu.get(abs(i - j), F(0)) for j in range(d)] for i in range(d)]; Gi, piv = inverse(G); assert all(p > 0 for p in piv)      # G > 0
    H, _ = inverse([r[1:] for r in G[1:]]); b = [mu.get(d - i, F(0)) for i in range(1, d)]; w = [F(0)] + [sum(x*y for x, y in zip(r, b)) for r in H]
    c = [w[i] + z*Gi[i][0]/Gi[0][0] for i in range(d)]; C = [[F(i == j + 1) for j in range(d - 1)] + [c[i]] for i in range(d)]
    assert mul(tr(C), mul(G, C)) == G                                # V is unitary
    return C, [G[0]] + [[F(0)]*d for _ in range(d - 1)], Gi
def twin(C, signs):                                                  # V^* R, where R v_i = signs[i] v_i. The two sets of v_i must be orthogonal
    return [[x*e for x, e in zip(r, signs)] for r in C]
def systems(C, E, Gi):
    d = len(C); Ct, Et = tr(C), tr(E); S = [sum(Gi, [])]
    while True:
        M = []
        for s in S: Y = mul(C, mul([s[d*i:d*i+d] for i in range(d)], Ct)); L = mul(E, Y); M += [sum(Q, []) for Q in (Y, L, mul(Y, Et), mul(L, Et))]
        S = list(reduce(M).values()); yield S
def compare(d, mu, signs=None, limit=200):                          # z = 1 against z = -1, or V against RV
    C, E, Gi = channel(d, mu, 1); C2 = channel(d, mu, -1)[0] if signs is None else twin(C, signs); assert signs is None or all(signs[i] == signs[j] or not mu.get(abs(i - j)) for i in range(d) for j in range(d)); D = [[], []]
    for k, (S, T) in enumerate(zip(systems(C, E, Gi), systems(C2, E, Gi)), 1):
        D[0].append(len(S)); D[1].append(len(T))
        if S != T: return k, D
        if len(S) == d*d or (k > 1 and D[0][-1] == D[0][-2]) or k == limit: return None, D
if __name__ == "__main__":
    d, g = int(sys.argv[1]), int(sys.argv[2]); mu = {0: F(1), g: F(1, 3)}
    flip = next((a[5:] for a in sys.argv[3:] if a[:5] == 'flip='), None); name = 'z = 1 and z = -1' if flip is None else f'flip v_i for i = {flip}'
    R = None if flip is None else [-1 if str(i) in flip.split(',') else 1 for i in range(d)]
    for a in sys.argv[3:]:
        if ':' in a: i, x = a.split(':'); mu[int(i)] = F(x)
    k, D = compare(d, mu, R); print(f"d={d}, mu = {{{', '.join(f'{i}: {x}' for i, x in mu.items() if i)}}}, {name}: first difference {k}, dims {D[0]} and {D[1]}")
