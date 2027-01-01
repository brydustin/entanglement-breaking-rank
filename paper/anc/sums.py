"""Section 4.
(A) Lemma 4.1 and Corollary 4.2 are linear in the 14 other planes.  So they also hold for real weights on any number of planes that satisfy (F1) with planes 1 and 2,
    if the weighted sums (F3)-(F5) are correct.  This is tested for families that contain many triples with L not zero.
(B) Lemma 4.1 and Proposition 4.3 for complete systems of 16 planes: Pauli orbits, and systems of planes span(e_i, f_j) for two unbiased bases."""
import sys
from common import *
rng = np.random.default_rng(3)

def features(V):
    """all entries of V M V^*, w w^*, and (V x V)s w^* as one real vector"""
    w = np.kron(V, V)@OMEGA; out = [np.outer(V[:, a], V[:, b].conj()).ravel() for a in range(2) for b in range(2)]+[np.outer(w, w.conj()).ravel()]+[np.outer(np.kron(V, V)@s, w.conj()).ravel() for s in SYM]
    z = np.concatenate(out); return np.r_[z.real, z.imag]
def target():
    F = np.eye(16).reshape(4, 4, 4, 4).transpose(0, 1, 3, 2).reshape(16, 16); z = np.concatenate([4*(a == b)*I4.ravel() for a in range(2) for b in range(2)]+[8/3*((np.eye(16)-F)/2).ravel()]+[np.zeros(256)]*3); return np.r_[z.real, z.imag]

def lemma41(V1, V2, others, weights):
    """left sides minus right sides of the 22 identities, and the three sums of Corollary 4.2 for (1,2) and for (2,1)"""
    a = np.zeros(22); b = np.zeros(6); mag = np.zeros(6)
    for V, c in zip(others, weights):
        T = Triple(V1, V2, V); s, m, k, L = T.s, T.m, T.kappa, T.L; col = 0; z = s[2]; sg = 1
        for i, j in ((0, 1), (1, 0)):          # (i,j) = indices 1,2 and exchanged
            a[col:col+11] += c*np.array([k*m[2], k*s[i]*s[j], k*m[i]*m[j], s[j]**2, s[j]*m[i], k*s[j]*m[j], k*k*s[j]**2, k*k*s[j]*m[i], k*k*m[i]**2, k*s[j]**2*m[2], k*s[j]*m[i]*m[2]]); col += 11
            v = np.array([L[2], k*s[j]*L[i], k*m[i]*L[i]]); b[3*i:3*i+3] += c*v; mag[3*i:3*i+3] += abs(c)*abs(v)
    s = z; rhs = np.array([6*s, 0, 0, 9-s*s, -4*s, 3+s*s, 3+s*s, 0, 3+s*s, 3*s+s**3, 0]); return a-np.r_[rhs, rhs], b, mag, s

for lam in (.45, .6, .75, .9):
    V1, V2 = standard_pair(lam, rng); fam = [v for v in (third(V1, V2, rng) for _ in range(420)) if v is not None]
    bad = np.array([abs(Triple(V1, V2, v).L).max() > 1e-6 for v in fam]); A = np.array([features(v) for v in fam]).T; rem = target()-features(V1)-features(V2)
    c0 = np.linalg.lstsq(A, rem, rcond=1e-11)[0]; res = abs(A@c0-rem).max(); a, b, mag, s = lemma41(V1, V2, fam, c0)
    print('(A) s = %.3f: %d planes, %d with L not 0; error of the weighted sums (F3)-(F5) %.0e, sum of weights %.6f; error in Lemma 4.1 %.0e, in Corollary 4.2 %.0e (sums of absolute values %s)' % (s, len(fam), bad.sum(), res, c0.sum(), abs(a).max(), abs(b).max(), np.round(mag, 2)))

def system_check(V, name):
    e = np.zeros(5); n = len(V); e[0] = max(pair(V[j], V[k])[3] for j in range(n) for k in range(n) if j != k); e[1] = abs(sum(features(v) for v in V)-target()).max()
    for j in range(n):
        for k in range(j+1, n):
            rest = [V[l] for l in range(n) if l not in (j, k)]; a, b, mag, s = lemma41(V[j], V[k], rest, np.ones(14)); e[2] = max(e[2], abs(a).max()); e[3] = max(e[3], abs(b).max())
            for v in rest: e[4] = max(e[4], abs(Triple(V[j], V[k], v).L).max())
    print('(B) %-34s errors: (F1) %.0e, (F3)-(F5) %.0e, Lemma 4.1 %.0e, Corollary 4.2 %.0e, largest |L_i| %.0e' % (name, *e))
for g, name in ((None, 'Pauli orbit'), ([[0, 1], [2], [3], [4], [5]], 'Pauli orbit, one zero s'), ([[0, 1], [2, 3], [4, 5]], 'Pauli orbit, three zero s')): system_check(pauli_system(rng, g), name)
system_check(bases_system(rng), 'two unbiased bases')
