"""Section 2.  (F1)-(F5) follow from Lemma 2.1 in every dimension d >= 3, with -1/(d-1), d, and 2d/(d-1) in place of -1/3, 4, and 8/3.
For d = 3 decompositions with 9 terms exist, so the statements can be tested there on numerical decompositions."""
import numpy as np
from scipy.optimize import least_squares
from common import *
d = 3; rng = np.random.default_rng(1); F = np.eye(d*d).reshape(d, d, d, d).transpose(0, 1, 3, 2).reshape(d*d, d*d)

def decomposition(t):
    iu = np.triu_indices(d*d)
    def vec(x):
        z = x.reshape(4, d*d, d); X, Y = z[0]+1j*z[1], z[2]+1j*z[3]; return X/np.linalg.norm(X, axis=1)[:, None], Y/np.linalg.norm(Y, axis=1)[:, None]
    def f(x):
        X, Y = vec(x); K = np.einsum('ka,kb->kab', X, Y).reshape(d*d, -1); M = (d+t)/d*K.T@K.conj()-np.eye(d*d)-t*F; return np.r_[M[iu].real, M[iu].imag]
    while True:
        r = least_squares(f, rng.normal(size=4*d**3), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=300)
        if abs(r.fun).max() < 1e-13: return vec(r.x)

for t in (-.3, -.1, .2, .5, .9):
    X, Y = decomposition(t); mu, tau, nu = 1/(d+t), t/(d+t), np.sqrt((1+d*t)/(d+t)); X = np.array([x*np.exp(-1j*np.angle(np.vdot(y, x))) for x, y in zip(X, Y)])
    xi, eta = np.array([1, 0]), np.array([nu, np.sqrt(1-nu**2)]); T = np.linalg.inv(np.stack([xi, eta], 1)); V = [np.stack([x, y], 1)@T for x, y in zip(X, Y)]; e = np.zeros(6)
    for j in range(9):
        e[0] = max(e[0], abs(dagger(V[j])@V[j]-I2).max())
        for k in range(9):
            if j == k: continue
            W = dagger(V[j])@V[k]; D = np.linalg.det(W); Z = W*np.exp(-.5j*np.angle(-D)); e[1] = max(e[1], abs(Z-dagger(Z)).max(), abs(D+np.exp(1j*np.angle(-D))/(d-1)))
            e[2] = max(e[2], abs(np.vdot(xi, Z@xi)*np.vdot(eta, Z@eta)-tau))
    for a in range(2):
        for b in range(2): M = np.zeros((2, 2)); M[a, b] = 1; e[3] = max(e[3], abs(sum(v@M@dagger(v) for v in V)-d*np.trace(M)*np.eye(d)).max())
    w = [np.kron(v, v)@OMEGA for v in V]; e[4] = abs(sum(np.outer(u, u.conj()) for u in w)-2*d/(d-1)*(np.eye(d*d)-F)/2).max(); e[5] = max(abs(sum(np.outer(np.kron(v, v)@s, u.conj()) for v, u in zip(V, w))).max() for s in SYM)
    print('d = 3, t = %4.1f: largest errors: isometry %.0e, (F1) %.0e, (F2) %.0e, (F3) %.0e, (F4) %.0e, (F5) %.0e' % (t, *e))
