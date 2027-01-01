"""Section 5.  Coordinates (z_0; z_1, z_2, z_3) of C^4 as in Step 5, u = e_1, u' = e_2.
(A) Step 1: for planes 1, 2 with V_1 u = V_2 u and third planes l: the dichotomy c_l = 0 or V_1^*V_l = V_2^*V_l, and the values of E_l and L_3.
(B) Step 2: the matrix V_l^* V_m for two planes of the form in Step 2.
(C) Steps 4 and 5: Lemma 5.2, equations (5.5)-(5.8), the coordinates (5.9), and the claims (a) and (b), for random t and random vectors xi, eta."""
import itertools
from scipy.optimize import brentq
from common import *
rng = np.random.default_rng(11); r3 = np.sqrt(3)

# (A)
V1 = np.array([[1, 0], [0, 1], [0, 0], [0, 0]], complex); V2 = np.array([[1, 0], [0, -1/3], [0, np.sqrt(8)/3], [0, 0]], complex); W = np.zeros(5); cnt = [0, 0, 0]
for _ in range(400):
    V = third(V1, V2, rng)
    if V is None: continue
    c = np.vdot(V1[:, 0], V[:, 0]); T = Triple(V1, V2, V); sg = np.sign(T.s[2]); s1, s2, s3 = T.s[0], T.s[1]*1, T.s[2]
    # change the sign of Z_12 such that s_3 = 1
    k, m, L3 = T.kappa*sg, T.m*np.array([sg, sg, 1]), T.L[2]*sg; W[0] = max(W[0], abs(s3*sg-1)); E = 1-k*m[2]-s1**2-s2**2-2*k*s1*s2; W[1] = max(W[1], abs(abs(c)-abs(s2+m[0])/2), abs(abs(c)-abs(s1+m[1])/2))
    if abs(c) < 1e-6: cnt[0] += 1; W[2] = max(W[2], abs(E-L3))
    else:
        cnt[1] += 1; W[3] = max(W[3], abs(dagger(V1)@V-dagger(V2)@V).max(), abs(k*np.sign(s1*s2)-1) if abs(s1) > 1e-6 else 0, abs(E+4*s1**2))
        if abs(L3) < 1e-6 and abs(s1) > 1e-6: cnt[2] += 1; W[4] = max(W[4], abs(abs(c)-abs(s1)), abs(E+4*abs(c)**2))
print('(A) third planes: %d with c = 0, %d with c not 0 (%d of these with L_3 = 0 and s_1 not 0); errors: s_12 = 1 %.0e, |c| %.0e, E = L_3 for c = 0 %.0e, equal products and E = -4 s_1^2 %.0e, |c| = |s_1| and E = -4|c|^2 %.0e' % (*cnt, *W))

# (B)
e = 0
for _ in range(1000):
    Vs = []
    for _ in range(2):
        th, p1, p2 = rng.uniform(0, 2*np.pi, 3); al, be, om = np.cos(th), np.sin(th)*np.exp(1j*p1)/r3, np.sqrt(2/3)*np.exp(1j*p2); Vs.append((al, be, om, np.array([[al, be.conjugate()], [r3*be, -al/r3], [0, om], [0, 0]])))
    (al, bl, ol, Vl), (am, bm, om, Vm) = Vs; o = al*bm.conjugate()-am*bl.conjugate(); M = np.array([[al*am+3*bl.conjugate()*bm, o], [-o.conjugate(), bl*bm.conjugate()+al*am/3+ol.conjugate()*om]]); e = max(e, abs(dagger(Vl)@Vm-M).max(), abs(dagger(Vl)@Vl-I2).max())
print('(B) formula for V_l^* V_m: error %.0e' % e)

# (C)
U4 = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])/r3; FOUR = [np.vstack([[1, 0], np.stack([np.zeros(3), u], 1)]).astype(complex) for u in U4]
def bloch(v): return np.array([np.vdot(v, g@v).real for g in SIG])
def spinor(r): v = np.array([1+r[2], r[0]+1j*r[1]]); return v/np.linalg.norm(v)
def vectors(t):
    """random xi, eta with <xi,eta> = nu and a a' = 9 tau"""
    nu2, tau = (1+4*t)/(4+t), t/(4+t); xi, eta = np.array([1, 0], complex), np.array([np.sqrt(nu2), np.sqrt(1-nu2)], complex)
    while True:
        A, B = [np.linalg.qr(rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2)))[0] for _ in range(2)]
        def g(s): return A@np.diag([np.exp(1j*s), np.exp(-1j*s)])@B
        h = lambda s: (1+2*bloch(g(s)@xi)[2])*(1+2*bloch(g(s)@eta)[2])-9*tau
        S = np.linspace(0, np.pi, 40); H = [h(s) for s in S]; I = [i for i in range(39) if H[i]*H[i+1] < 0]
        if I: s = brentq(h, S[I[0]], S[I[0]+1], xtol=1e-15); return g(s)@xi, g(s)@eta, tau
def f2(Va, Vb, xi, eta, tau):
    p, s, n, err = pair(Va, Vb); return err, abs((s/r3+n@bloch(xi))*(s/r3+n@bloch(eta))-3*tau)
W = np.zeros(9); mn = np.full(4, 9.); best = 0; cnt = [0, 0]; num = 60
for _ in range(num):
    t = rng.uniform(-.25, 1); t = t if abs(t) > .02 else .3; xi, eta, tau = vectors(t); x, y = bloch(xi), bloch(eta); p, p1 = (1-x[2])/r3, (1-y[2])/r3; x, y = x[0]+1j*x[1], y[0]+1j*y[1]; dot = lambda u, v: (u*np.conj(v)).real
    W[0] = max(W[0], abs(dot(x, y)+p*p1-6*tau)); c = p1*x+p*y; mn[0] = min(mn[0], abs(c)); h0 = 1j*c/abs(c); la = dot(h0, x)/p; ro, ro1 = (x/(p*h0)).imag, (y/(p1*h0)).imag; g = la**2-1
    W[1] = max(W[1], abs(x-p*h0*(la+1j*ro)), abs(y-p1*h0*(-la+1j*ro1)), abs((g+ro**2)*(g+ro1**2)-2*(ro*ro1-g))/(1+ro**2*ro1**2)); mn[1] = min(mn[1], abs(p*p1*(1-la**2)-3*tau)/abs(tau))
    A = {s: (x+s*p*h0)*(y+s*p1*h0) for s in (1, -1)}; W[2] = max(W[2], max(abs(A[s]-p*p1*h0**2*(1-la**2-ro*ro1+1j*(la*(ro1-ro)+s*(ro+ro1)))) for s in (1, -1))); Ee = {s: 1j*A[s]/abs(A[s]) for s in (1, -1)}; mn[2] = min(mn[2], abs((Ee[1]/Ee[-1]).imag)); C = []
    for kind in range(3):
        for th in (1, -1):
            for a, b in itertools.product((1, -1), repeat=2):
                e1, e3 = a*Ee[th], b*Ee[-th]; Y, Z, h = (e1+e3)/2, (e1-e3)/2, th*h0; C.append((kind, th, Y, Z, np.stack([np.r_[0, np.roll([0, Y, Z], kind)], np.r_[1, np.roll([h, np.conj(h)*Z, np.conj(h)*Y], kind)]/r3], 1))); mn[3] = min(mn[3], abs(Y*np.conj(Z))); W[3] = max(W[3], abs((Y*np.conj(Z)).real))
    for q in C:
        W[4] = max(W[4], abs(dagger(q[4])@q[4]-I2).max())
        for P in FOUR: e1, e2 = f2(P, q[4], xi, eta, tau); W[5] = max(W[5], e1); W[6] = max(W[6], e2)
    ok = np.zeros((24, 24), bool)
    for i in range(24):
        for j in range(24):
            if i == j: continue
            k1, t1, Y, Z, V = C[i]; k2, t2, Y2, Z2, V_ = C[j]; e1, e2 = f2(V, V_, xi, eta, tau); ok[i, j] = max(e1, e2) < 1e-7
            if ok[i, j] and (k1, t1) == (k2, t2): cnt[0] += 1; W[7] = max(W[7], abs(Y+Y2), abs(Z+Z2))
            if k1 == 0 and k2 == 1:          # claim (b): equality of the two absolute values <=> the printed equation
                M = dagger(V)@V_; H = np.conj(h0)**2; W[8] = max(W[8], abs((abs(M[0, 1])**2-abs(M[1, 0])**2)*3/2-((Y*np.conj(Z)*H*Z2).real-(Z2*np.conj(Y2)*H*Y).real)))
    nb = [set(np.nonzero(r)[0]) for r in ok]; b = 0
    def grow(R, P, X):
        global b
        if not P and not X: b = max(b, len(R)); return
        for z in list(P): grow(R | {z}, P & nb[z], X & nb[z]); P = P-{z}; X = X | {z}
    grow(set(), set(range(24)), set()); best = max(best, b)
print('(C) %d values of (t, xi, eta): errors: (5.7) %.0e, Lemma 5.2 %.0e, A_+- %.0e, Re Y conj(Z) %.0e, isometries (5.9) %.0e, (F1) %.0e and (F2) %.0e with the four planes, pairs in one class are v -> -v %.0e (%d pairs), equation in (b) %.0e' % (num, *W[:8], cnt[0], W[8]))
print('    smallest values: |p\'x + p y| %.3f, |pp\'(1 - lambda^2) - 3 tau|/|tau| %.3f, |Im E_+/E_-| %.3f, |Y conj(Z)| %.3f;  largest set of candidates that satisfy (F1), (F2): %d (12 are needed)' % (*mn, best))
