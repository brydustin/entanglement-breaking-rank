"""(A) The sum over all planes and the orthonormal basis of axes, for orbits of the two-qubit Pauli group, seen from every one of the 16 planes.
(B) The multiplicities of six unit numbers with sum 0 and no two opposite.
(C) The matrices J(z) for random unit vectors z, z', and their entries at the axes of a pair of planes.
(D) The lemma on sign matrices by enumeration."""
import itertools
from common import *
rng = np.random.default_rng(2); W = np.zeros(8)
def contract(z, X):
    """iota_z for the columns of X, which are vectors of C^4 x C^4"""
    return np.sqrt(2)*np.einsum('i,ijk->jk', z.conj(), X.reshape(4, 4, -1))
def J(z):
    """i(1-2 P_z) in the basis B6, P_z the projection onto z^C^4"""
    Q = np.linalg.qr(np.stack([z]+list(rng.normal(size=(3, 4))+0j), 1))[0]; P = sum(np.outer(wedge(z, Q[:, j]), wedge(z, Q[:, j]).conj()) for j in (1, 2, 3)); return 1j*dagger(B6)@(np.eye(16)-2*P)@B6
unit = lambda z: z/np.linalg.norm(z); rand = lambda n: unit(rng.normal(size=n)+1j*rng.normal(size=n))
for g in (None, [[0, 1], [2], [3], [4], [5]], [[0, 1], [2, 3], [4], [5]], [[0, 1], [2, 3], [4, 5]]):
    while True:                                                    # no two planes meet, that is, |s| < 1 for all pairs
        V = pauli_system(rng, g)
        if max(abs(pair(V[0], v)[1]) for v in V[1:]) < 1-1e-3: break
    for j in range(16):
        V1 = V[j]; w = w6(V1); br = lambda x: np.sqrt(6)*(w@x); U = np.zeros((6, 6), complex); A = np.zeros((6, 6)); lines = []
        for k in range(16):
            if k == j: continue
            phi, s, n, e = pair(V1, V[k]); Vk = V[k]*np.exp(-1j*phi); u = (w+w6(Vk))/2; U += np.outer(u, u.conj())
            if abs(s) < 1e-9: W[0] = max(W[0], abs(abs(u@u)-1/3)); continue
            a, b, p, q = real_axes(u); A += (p*q.conjugate()).imag*(np.outer(a, b)-np.outer(b, a)); lines += [a, b]
            xi = rand(2); Z = dagger(V1)@Vk; W[1] = max(W[1], abs(s*np.vdot(xi, Z@xi)-(p*q.conjugate()).imag*(a@J(V1@xi)@b)))
        W[2] = max(W[2], abs(U-2/3*np.eye(6)-np.outer(w, w.conj())).max()); W[3] = max(W[3], abs(A-6*np.outer(w, w.conj()).imag).max())
        G = np.abs(np.array(lines)@np.array(lines).T); W[4] = max(W[4], np.minimum(G, abs(G-1)).max())
        e = []
        for x in lines:
            if all(abs(x@y) < .5 for y in e): e.append(x)
        W[4] = max(W[4], abs(len(e)-6)); M = np.array([[abs((br(x)*br(y).conjugate()).imag) < 1e-7 for y in e] for x in e]); W[5] = max(W[5], M.sum(1).max()-2)
print('(A) errors: u_k real if s_1k = 0 %.0e, sum of u_k u_k^* %.0e, imaginary part %.0e, orthonormal basis of axes %.0e; largest number of pairs without a plane in a row %d' % (W[0], W[2], W[3], W[4], W[5]+1))
def partitions(n, m):
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for p in partitions(n-k, k): yield (k,)+p
found = []
for p in partitions(6, 6):
    m = np.array(p); best = 0
    for _ in range(60):
        r = least_squares(lambda x: [m@np.cos(x), m@np.sin(x)], rng.uniform(0, 2*np.pi, len(m)), xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if max(abs(r.fun)) < 1e-12: z = np.exp(1j*r.x); best = max(best, min([abs(z[i]+z[j]) for i in range(len(m)) for j in range(i)] or [0]))
    if best > 1e-3: found.append(p)
print('(B) multiplicities that occur:', found)
X = np.zeros(4)
for _ in range(1000):
    z, y = rand(4), rand(4); J1, J2 = J(z), J(y); X[0] = max(X[0], abs(J1.imag).max(), abs(J1+J1.T).max(), abs(J1@J1.T-np.eye(6)).max()); C = contract(z, B6); X[1] = max(X[1], abs(J1-2*(dagger(C)@C).imag).max())
    wz = dagger(B6)@wedge(z, y); X[2] = max(X[2], abs(np.diag(J1@J2.T)-2*abs(np.vdot(z, y))**2+1-4*abs(wz)**2).max())
print('(C) 1000 pairs z, z\': J(z) real, antisymmetric, orthogonal %.0e; entries by contraction %.0e; diagonal of J(z)J(z\')^T %.0e; entries at the axes %.0e' % (X[0], X[1], X[2], W[1]))
n = 0; iu = np.triu_indices(6, 1)
for bits in itertools.product((1, -1), repeat=15):
    S = np.zeros((6, 6), int); S[iu] = bits; S -= S.T
    if abs(S@S.T-5*np.eye(6, dtype=int)).max() == 0: n += 1
print('(D) antisymmetric sign matrices with S S^T = 5: %d of 32768' % n)
