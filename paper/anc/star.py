"""The planes seen from one of them: the lemma on the vectors u_k and the lemma on two axes, for the random triples of triples.py.
The phases are chosen such that V_1^*V_2 and V_1^*V_3 are Hermitian, so Psi is the phase of V_2^*V_3."""
import pickle
from common import *

W = np.zeros(10); cnt = [0, 0]
for V1, V2, V3 in pickle.load(open('triples.pkl', 'rb')):
    T = Triple(V1, V2, V3); s = T.s
    if abs(T.L).max() > 1e-7 or min(abs(s[1]), abs(s[2])) < 1e-3 or max(abs(s[1]), abs(s[2])) > 1-1e-6: continue
    V2 = V2*np.exp(-1j*pair(V1, V2)[0]); V3 = V3*np.exp(-1j*pair(V1, V3)[0]); T = Triple(V1, V2, V3); s = T.s; psi = np.exp(1j*T.Phi)
    w1, w2, w3 = w6(V1), w6(V2), w6(V3); br = lambda x: np.sqrt(6)*(w1@x); u2, u3 = (w1+w2)/2, (w1+w3)/2
    W[0] = max(W[0], abs(np.vdot(w1, w2)+1/3), abs(np.vdot(w1, w3)+1/3), abs(np.vdot(w2, w3)+psi**2/3), abs(abs(w1@w2)**2-4/9*(1-s[2]**2)))
    be = w1@w2; S = be+w1@w3+w2@w3; W[1] = max(W[1], abs(be.conjugate()*S-2/9*(1-psi**2)-4/9*s[2]*(psi*T.m[2]-s[2])))
    (a2, b2, p2, q2), (a3, b3, p3, q3) = real_axes(u2), real_axes(u3)
    for a, b, p, q, u, sk in ((a2, b2, p2, q2, u2, s[2]), (a3, b3, p3, q3, u3, s[1])):
        W[2] = max(W[2], abs(np.vdot(u, u)-1/3), abs((p*a+q*b)/np.sqrt(6)-u).max(), abs(abs(p)-1), abs(abs(q)-1), abs(br(a)-p), abs(br(b)-q), abs(a@b), abs((p*q.conjugate()).imag**2-sk**2))
    W[3] = max(W[3], min(abs(3*S-(1-psi**2)*X) for X in (p2**2, q2**2)), min(abs(3*S-(1-psi.conjugate()**2)*X) for X in (p3**2, q3**2)))
    G = [(abs(x@y), abs(x@y-(br(x)*br(y).conjugate()).real)) for x in (a2, b2) for y in (a3, b3)]; G.sort()
    W[4] = max(W[4], G[2][0]); cnt[int(abs(T.vs) > 1e-6)] += 1
    if abs(T.vs) > 1e-6: W[5] = max(W[5], G[3][1])
    else: W[5] = max(W[5], G[3][0])
print('%d triples in case (a), %d in case (b); errors: products of the vectors Omega %.0e; formula for the sum S %.0e; the vectors u_k %.0e; 3S %.0e; three of the four products of axes vanish %.0e; the fourth %.0e' % (*cnt, *W[:6]))
