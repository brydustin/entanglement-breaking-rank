"""Tests of the intermediate claims in DIMENSION3.md (channels on M_3). 'Reducible' = S_1 commutes with a
nontrivial projection. bad = S_1 < S_2 < S_3 strictly, dim S_1 >= 3, dim S_3 <= 7 (the theorem: never happens)."""
import os; os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np, sys, time
from collections import Counter
from multiprocessing import Pool
from scipy.optimize import least_squares
from scipy.linalg import null_space
from search3 import chain, dag
d = 3
def S1(A): return np.einsum('iba,jbc->ijac', np.conj(A), A).reshape(-1, 3, 3)
def reducible(A):
    C = np.concatenate([np.kron(s, np.eye(3)) - np.kron(np.eye(3), s.T) for s in S1(A)]); s = np.linalg.svd(C, compute_uv=False)
    return int(np.sum(s < 1e-6)) > 1
def bad(D): return len(set(D[:3])) == 3 and D[0] >= 3 and D[2] <= 7
def tp(M):
    w, U = np.linalg.eigh(np.einsum('iba,ibc->ac', M.conj(), M)); return None if w.min() < 1e-4 else M@(U@np.diag(w**-.5)@dag(U))
def cr(r, *s): return r.normal(size=s) + 1j*r.normal(size=s)
def frame(v, w):                       # unitary sending e_0 -> v, e_1 -> w for orthonormal v, w
    return np.column_stack([v, w, np.conj(np.cross(v, w))])
def unit(v): return v/np.linalg.norm(v)
def small_S2(arg):                     # claim D2: N = 2 and dim S_2 <= 6 forces S_1 reducible
    seed, T = arg; r = np.random.default_rng(seed); t = time.time(); C = Counter()
    while time.time() - t < T:
        n = 36
        def f(x):
            A = (x[:18] + 1j*x[18:36]).reshape(2, 3, 3); W = (x[36:63] + 1j*x[63:]).reshape(3, 3, 3)
            X = np.einsum('iab,uxbc,jec->uijxae', A, np.einsum('iab,ubc,jec->uijae', A, W, A.conj()).reshape(3, -1, 3, 3), A.conj())
            q = np.einsum('uijxaa->uijx', X).ravel(); G = np.einsum('iba,ibc->ac', A.conj(), A) - np.eye(3); g = np.einsum('uab,vab->uv', W, W.conj()) - np.eye(3)
            return np.concatenate([q.real, q.imag, G.real.ravel(), G.imag.ravel(), g.real.ravel(), g.imag.ravel()])
        z = least_squares(f, np.concatenate([r.normal(size=36)*.4*(r.random(36) < r.choice([.5, .8, 1])), r.normal(size=54)*.25]), max_nfev=40, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if z.cost > 1e-22: C['no solution'] += 1; continue
        A = (z.x[:18] + 1j*z.x[18:36]).reshape(2, 3, 3); D = chain(A)
        if D is None: C['unclear'] += 1; continue
        C[(D, 'reducible' if reducible(A) else 'IRREDUCIBLE')] += 1
    return C
def families(arg):                     # structured families with V adapted to their special vectors
    seed, T = arg; r = np.random.default_rng(seed); t = time.time(); C = Counter(); e = np.eye(3)
    while time.time() - t < T:
        kind = r.choice(['pair', 'block', 'reset']); M = np.zeros((2, 3, 3), complex)
        if kind == 'pair':             # x, y pure with orthogonal outputs: A = xx* + pz*, B = yy* + p'z*
            M[0, 0, 0] = M[1, 1, 1] = 1; M[:, :, 2] = cr(r, 2, 3)*(r.random((2, 3)) < .7)
        elif kind == 'block':          # x pure, K x orthogonal to K x^perp
            M[:, 0, 0] = cr(r, 2); M[:, 1:, 1:] = cr(r, 2, 2, 2)*(r.random((2, 2, 2)) < .75)
        else:                          # x -> plane, x^perp -> one vector
            M[:, 1:, 0] = cr(r, 2, 2); M[:, 0, 1:] = cr(r, 2, 2)
        A = tp(M)
        if A is None: continue
        # special vectors: basis, pure vectors (kernels of singular elements) and their N_1-partners, before and after A
        vs = [e[i].astype(complex) for i in range(3)]
        for s in np.roots(np.poly1d([1.])*np.polyfit([0, 1, -1, 2], [np.linalg.det(A[0] + q*A[1]) for q in (0, 1, -1, 2)], 3)) if True else []:
            k = null_space(A[0] + s*A[1], rcond=1e-7)
            if k.shape[1] == 1: vs.append(k[:, 0])
        pairs = []
        for v in vs:
            out = np.einsum('iab,b->ia', A, v); P = np.einsum('iab,ja->jib', A.conj(), out).reshape(-1, 3).conj()
            q = null_space(np.einsum('iab,ja->jib', A, out.conj()).reshape(-1, 3), rcond=1e-7)
            if q.shape[1] == 1: pairs.append((unit(v), unit(q[:, 0])))
        if r.random() < .3 or not pairs: V = np.linalg.qr(cr(r, 3, 3))[0]
        else:
            a, b = pairs[r.integers(len(pairs))]; p, q = pairs[r.integers(len(pairs))]
            if r.random() < .5: a, b = b, a
            V = frame(a, b)@np.diag(np.exp(2j*np.pi*r.random(3)))@dag(frame(p, q))
        B = V@A; D = chain(B)
        if D is None: C['unclear'] += 1; continue
        red = reducible(B); C[(kind, 'reducible' if red else 'irreducible', D)] += 1
        if bad(D): C['BAD'] += 1
        if D[0] == 4 and not red and len(set(D)) > 1 and D[1] < 7: C['VIOLATES D2'] += 1
        if D[0] == 4 and not red and D[1] == 4: C['irreducible, S_1 = S_2'] += 1
    return C
if __name__ == "__main__":
    mode, T, procs = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
    with Pool(procs) as P: C = sum(P.map(globals()[mode], [(31*procs + s, T) for s in range(procs)]), Counter())
    print(mode, "samples", sum(v for k, v in C.items() if isinstance(k, tuple)), {k: v for k, v in C.items() if isinstance(k, str)})
    for k, v in sorted(((k, v) for k, v in C.items() if isinstance(k, tuple)), key=lambda e: str(e[0])): print("  ", *k, v)
