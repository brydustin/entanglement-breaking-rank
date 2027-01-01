"""Theorem 11. Two classical channels on d symbols whose operator systems agree up to power m and differ from m+1 on, for ever.
(i)  d = a+b+2, a and b coprime:            m = ab.      Symbols p_i (i mod a), q_j (j mod b), r, s.
     p_i -> p_{i+1}, q_j -> q_{j+1}, r -> r, p_0 also -> q_0, r.   s -> r and all q_j with j != 0;  second channel: s -> p_1 as well.
(ii) d = a+b+1, a < b coprime:              m = a(b-1).  No r.   s -> all q_j with j != a mod b;    second channel: s -> p_1 as well."""
import numpy as np
from math import gcd
def pair(a, b, r):
    d = a + b + 1 + r; M = np.zeros((d, d), int)                # M[y, x] = 1 if x -> y; s is the last symbol
    for i in range(a): M[(i+1) % a, i] = 1
    for j in range(b): M[a + (j+1) % b, a + j] = 1
    M[a, 0] = 1
    if r: M[a+b, a+b] = M[a+b, 0] = M[a+b, d-1] = 1
    for j in range(b):
        if j != (0 if r else a % b): M[a + j, d-1] = 1
    B = M.copy(); B[1 % a, d-1] = 1; return M, B
def graphs(M, k):
    P = np.eye(len(M), dtype=int); out = []
    for _ in range(k): P = (M@P > 0).astype(int); out.append(P.T@P > 0)
    return out
def first_difference(M, B):
    K = len(M)**2; G, H = graphs(M, K), graphs(B, K); D = [k+1 for k in range(K) if (G[k] != H[k]).any()]
    assert D == list(range(D[0], K+1)); return D[0]
def kraus(M):                                                    # Kraus operators |y><x| / sqrt(outdegree)
    d = len(M); return [np.outer(np.eye(d)[y], np.eye(d)[x])/np.sqrt(M[:, x].sum()) for x in range(d) for y in range(d) if M[y, x]]
def systems(A, k):                                               # projections onto S_1, ..., S_k in M_d = C^(d*d), from the Kraus operators
    A = np.array(A); d = A.shape[1]; S = np.eye(d).reshape(1, d, d); out = []
    for _ in range(k):
        X = np.einsum('iba,xbc,jce->ijxae', A, S, A, optimize=True).reshape(-1, d*d); X = X[np.abs(X).sum(1) > 0]
        U, s, V = np.linalg.svd(X.T@X); V = V[s > 1e-9*s[0]]; out.append(V.T@V); S = V.reshape(-1, d, d)
    return out
if __name__ == "__main__":
    n1 = n2 = 0
    for a in range(1, 11):
        for b in range(1, 14):
            if gcd(a, b) > 1: continue
            assert first_difference(*pair(a, b, 1)) == a*b + 1, (a, b); n1 += 1
            if a < b: assert first_difference(*pair(a, b, 0)) == a*(b-1) + 1, (a, b); n2 += 1
    print(f"(i) holds for {n1} pairs (a, b), (ii) for {n2}")
    for a, b, r in ((1, 2, 1), (2, 1, 1), (2, 3, 0), (2, 3, 1)):  # the same from Kraus operators and operator systems
        M, B = pair(a, b, r); m = a*b if r else a*(b-1); P, Q = systems(kraus(M), m+3), systems(kraus(B), m+3)
        same = [np.allclose(x, y, atol=1e-6) for x, y in zip(P, Q)]; assert same == [True]*m + [False]*3, same
    print("operator systems computed from Kraus operators agree with this for d = 5, 6, 7")
