"""Sections 3 and 6.
(A) The expansion of equation (3.2) into the scalar part (3.3) and the vector part (3.4), for random numbers s_i, vectors n_i with |n_i|^2 = 1 + s_i^2/3, and random Phi.
(B) Lemma 3.1 and equation (4.1) for random triples of planes that satisfy (F1).
(C) Proposition 6.1 for the triples in (B) with L_1 = L_2 = L_3 = 0."""
import sys, pickle
from common import *
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 5); n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
r3 = np.sqrt(3)
def eq_32(T):
    s, nn = T.s, T.n; N = [s[i]/r3*I2+dot_sigma(nn[i]) for i in range(3)]; A = (1-s[2]**2/3)*I2+s[2]/r3*dot_sigma(nn[2]); B = 2*s[2]/r3*I2+dot_sigma(nn[2]); e = np.exp(1j*T.Phi)
    return r3*(N[1]@A@N[1]+N[0]@A@N[0])-e*N[1]@B@N[0]-e.conjugate()*N[0]@B@N[1]-2*r3*(1-s[2]**2)*I2
def eq_33(T): return T.s@T.r+T.s[2]*T.L[2]+r3*T.vs*T.D
def eq_34(T):
    s, m, q, r, (n1, n2, n3) = T.s, T.m, T.q, T.r, T.n
    return (r[0]+s[2]*q[1])*n1+(r[1]+s[2]*q[0])*n2-r[2]*n3+T.vs/r3*(s[0]*np.cross(n2, n3)+s[1]*np.cross(n3, n1)-2*s[2]*np.cross(n1, n2))
e = 0
for _ in range(2000):
    s = rng.uniform(-1, 1, 3); v = rng.normal(size=(3, 3)); v = v/np.linalg.norm(v, axis=1)[:, None]*np.sqrt(1+s**2/3)[:, None]; T = Triple.from_numbers(s, v, rng.uniform(0, 2*np.pi))
    e = max(e, abs(eq_32(T)-2/r3*eq_33(T)*I2-2*dot_sigma(eq_34(T))).max())
print('(A) 2000 random points: (3.2) = 2/sqrt(3) (3.3) + 2 (3.4).sigma, largest error %.0e' % e)

W = np.zeros(8); kinds = [0, 0, 0]; bad = 0; mx = 0; keep = []
while len(keep) < n:
    V1, V2 = standard_pair(rng.uniform(1/3, 1)*rng.choice([-1, 1]), rng); V3 = third(V1, V2, rng)
    if V3 is None: continue
    keep.append((V1, V2, V3)); T = Triple(V1, V2, V3); s, m, q, r, L, k = T.s, T.m, T.q, T.r, T.L, T.kappa; W[0] = max(W[0], T.err, abs(dagger(V3)@V3-I2).max()); W[1] = max(W[1], abs(eq_32(T)).max())
    W[2] = max(W[2], np.ptp(s*L)); W[3] = max(W[3], abs(L@T.n).max()); W[4] = max(W[4], abs(r3*T.vs*T.D+s@r+s[0]*L[0]))
    for i in range(3):
        for j in range(3):
            if i == j: continue
            l = 3-i-j; W[5] = max(W[5], abs((1-s[i]**2)*(L[i]+r[i])+q[i]*(s[j]*m[j]+s[l]*m[l]+2*s.prod())), abs((L[i]+r[i])*(m[j]+s[i]*s[l])+q[i]*(s[j]+s[l]*m[i])))
    W[6] = max(W[6], abs(L@L+s**3@L+k*m@L+2*k*(s[1]*s[2]*L[0]+s[2]*s[0]*L[1]+s[0]*s[1]*L[2]))); mx = max(mx, abs(L).max())
    if abs(L).max() > 1e-7: bad += 1; continue
    if (abs(s) > 1e-6).sum() < 2: kinds[2] += 1; continue
    if abs(T.vs) < 1e-6: kinds[0] += 1; W[7] = max(W[7], abs(m-k*s).max())
    else:
        th = np.arctan2(q/T.vs, s); kinds[1] += 1; W[7] = max(W[7], abs(s-np.cos(th)).max(), max(abs(m[i]+np.cos(th.sum()-th[i])) for i in range(3)), abs(np.exp(1j*T.Phi)+np.exp(1j*th.sum())))
print('(B) %d random triples with (F1): largest errors: (F1) %.0e, (3.2) %.0e, Lemma 3.1: (1) %.0e, (2) %.0e, (3) %.0e, (4) %.0e, equation (4.1) %.0e;  L is not zero for %d triples, largest |L_i| %.2f' % (n, *W[:7], bad, mx))
print('(C) triples with L = 0: %d in case (a), %d in case (b), %d with fewer than two nonzero s_i; largest error in Proposition 6.1: %.0e' % (*kinds, W[7]))
pickle.dump(keep, open('triples.pkl', 'wb'))
