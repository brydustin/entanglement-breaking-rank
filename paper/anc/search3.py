"""Search for long chains S_1 < S_2 < ... for channels on M_3.
Mode 'discrete': Kraus space spanned by random sparse matrices with small Gaussian-integer entries,
made trace preserving with the Perron eigenvector Q of the adjoint map (B_i = Q^{1/2} A_i Q^{-1/2}).
Mode 'solve': least squares for a channel and W with W orthogonal to S_3."""
import os; os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np, sys, time
from collections import Counter
from multiprocessing import Pool
from scipy.optimize import least_squares
d = 3; dag = lambda A: A.conj().T
def span(X, tol=1e-7):
    U, s, _ = np.linalg.svd(X, full_matrices=False); return U[:, s > tol*max(s[0], 1e-300)], s
def chain(A, kmax=9):
    """dimensions of S_k; None if a rank decision is numerically unclear"""
    A = np.array(A); S = np.eye(d).reshape(1, d, d)/np.sqrt(d); D = []
    for _ in range(kmax):
        X = np.einsum('iba,xbc,jce->ijxae', A.conj(), S, A).reshape(-1, d*d).T
        U, s = span(X); r = U.shape[1]
        if (r < len(s) and s[r]/s[0] > 1e-11) or s[r-1]/s[0] < 1e-5: return None
        D.append(r); S = U.T.reshape(-1, d, d)
        if len(D) > 1 and D[-1] == D[-2]: break
    return tuple(D)
def perron(A):
    A = np.array(A); M = sum(np.kron(dag(a), a.T) for a in A)          # row-major matrix of Q -> sum A^* Q A
    w, V = np.linalg.eig(M); i = np.argmax(w.real)
    if w[i].real < 1e-9: return None
    Q = V[:, i].reshape(d, d); Q = Q/np.trace(Q) if abs(np.trace(Q)) > 1e-9 else Q; Q = (Q + dag(Q))/2
    e, U = np.linalg.eigh(Q)
    if e.min() < 1e-5: return None
    h = U@np.diag(e**.5)@dag(U); g = U@np.diag(e**-.5)@dag(U); B = np.array([h@a@g for a in A])/np.sqrt(w[i].real)
    return B if np.allclose(np.einsum('iba,ibc->ac', B.conj(), B), np.eye(d), atol=1e-9) else None
def discrete(arg):
    seed, T = arg; rng = np.random.default_rng(seed); t = time.time(); C = Counter(); ex = {}
    vals = np.array([1, 1, 1, -1, 1j, -1j, 2])
    while time.time() - t < T:
        N = int(rng.integers(2, 5)); p = rng.uniform(.15, .6)
        A = [rng.choice(vals[:3] if rng.random() < .4 else vals, size=(d, d))*(rng.random((d, d)) < p) for _ in range(N)]
        B = perron(A)
        if B is None: continue
        D = chain(B)
        if D is None: C['unclear'] += 1; continue
        C[D] += 1; ex.setdefault(D, A)
    return C, ex
def solve(arg):
    seed, T = arg; rng = np.random.default_rng(seed); t = time.time(); C = Counter(); ex = {}
    while time.time() - t < T:
        N = int(rng.choice([2, 2, 3, 3, 4])); th = rng.uniform(0, np.pi/3); W = np.diag(np.cos(th + 2*np.pi*np.arange(3)/3))
        if rng.random() < .4: W = np.diag([1., -1, 0])
        def f(x):
            A = (x[:N*9] + 1j*x[N*9:]).reshape(N, d, d); X = W[None]
            for _ in range(3): X = np.einsum('iab,xbc,jec->ijxae', A, X, A.conj()).reshape(-1, d, d)
            t = np.einsum('xaa->x', X); G = np.einsum('iba,ibc->ac', A.conj(), A) - np.eye(d)
            return np.concatenate([t.real, t.imag, G.real.ravel(), G.imag.ravel()])
        r = least_squares(f, rng.normal(size=2*N*9)*rng.choice([.15, .4, .8])*(rng.random(2*N*9) < rng.choice([.4, .7, 1])), max_nfev=45, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if r.cost > 1e-22: C['no solution'] += 1; continue
        A = (r.x[:N*9] + 1j*r.x[N*9:]).reshape(N, d, d); D = chain(A)
        C[D if D else 'unclear'] += 1; ex.setdefault(D, A)
    return C, ex
if __name__ == "__main__":
    mode, T, procs = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
    with Pool(procs) as P: R = P.map({'discrete': discrete, 'solve': solve}[mode], [(1000*procs + s, T) for s in range(procs)])
    C = sum((r[0] for r in R), Counter()); print(mode, "samples", sum(C.values()))
    strict = lambda D: len(set(D)) if isinstance(D, tuple) else 0
    for D, n in sorted(C.items(), key=lambda e: (-strict(e[0]), -e[1]))[:40]: print(f"  strict length {strict(D)}: {D} x{n}")
    L = max(map(strict, C)); shown = 0
    for r in R:
        for D, A in r[1].items():
            if strict(D) == L and shown < 3: print(D, np.round(np.array(A), 4).tolist()); shown += 1
