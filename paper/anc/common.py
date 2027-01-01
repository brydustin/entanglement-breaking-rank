"""Functions shared by the checks of dimension_four.pdf.  The notation is the notation of the note.
An isometry V is a complex 4x2 matrix.  Section numbers refer to dimension_four.pdf."""
import numpy as np
from scipy.optimize import least_squares

SIG = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]], complex)]
I2, I4 = np.eye(2), np.eye(4)
OMEGA = np.array([0, 1, -1, 0], complex)/np.sqrt(2)              # the singlet in C^2 x C^2
SYM = [np.array([1, 0, 0, 0], complex), np.array([0, 0, 0, 1], complex), np.array([0, 1, 1, 0], complex)/np.sqrt(2)]

def dagger(a): return a.conj().T
def dot_sigma(n): return sum(n[a]*SIG[a] for a in range(3))
def adj(N): return np.trace(N)*I2-N

def pair(Vj, Vk):
    """phi, s, n and the error of (F1) for V_j^* V_k = e^{i phi} Z,  sqrt(3) Z = s/sqrt(3) + n.sigma"""
    W = dagger(Vj)@Vk; d = np.linalg.det(W); phi = np.angle(-d)/2; Z = W*np.exp(-1j*phi)
    err = max(abs(Z-dagger(Z)).max(), abs(abs(d)-1/3)); Z = (Z+dagger(Z))/2
    return phi, 1.5*np.trace(Z).real, np.array([np.sqrt(3)/2*np.trace(Z@g).real for g in SIG]), err

class Triple:
    """the numbers of Section 3; index i belongs to the pair that does not contain plane i"""
    def __init__(self, V1, V2, V3):
        p1, s1, n1, e1 = pair(V2, V3); p2, s2, n2, e2 = pair(V3, V1); p3, s3, n3, e3 = pair(V1, V2)
        self.err = max(e1, e2, e3); self.s = np.array([s1, s2, s3]); self.n = np.array([n1, n2, n3]); self.Phi = p1+p2+p3; self.fill()
    @classmethod
    def from_numbers(cls, s, n, Phi): t = cls.__new__(cls); t.s, t.n, t.Phi, t.err = np.array(s), np.array(n), Phi, 0; t.fill(); return t
    def fill(self):
        s, n = self.s, self.n; self.kappa, self.vs = np.cos(self.Phi), np.sin(self.Phi); self.D = np.linalg.det(n)
        self.m = np.array([n[(i+1) % 3]@n[(i+2) % 3]-s[(i+1) % 3]*s[(i+2) % 3]/3 for i in range(3)])
        self.q = self.m-self.kappa*s; self.r = s-self.kappa*self.m
        self.L = np.array([self.r[i]+s[(i+1) % 3]*self.q[(i+2) % 3]+s[(i+2) % 3]*self.q[(i+1) % 3] for i in range(3)])

def standard_pair(lam, rng=None):
    """V_1, V_2 with V_1^*V_2 = Z Hermitian with eigenvalues lam, -1/(3 lam)"""
    U = np.eye(2) if rng is None else np.linalg.qr(rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2)))[0]
    ev = np.array([lam, -1/(3*lam)]); Z = U@np.diag(ev)@dagger(U); R = U@np.diag(np.sqrt(np.maximum(1-ev**2, 0)))@dagger(U)
    return np.vstack([I2, np.zeros((2, 2))]).astype(complex), np.vstack([Z, R]).astype(complex)

def residual_F1(Va, V):
    W = dagger(Va)@V; d = np.linalg.det(W); R = W+3*d*dagger(W); return np.r_[R.real.ravel(), R.imag.ravel(), abs(d)**2-1/9]

def third(V1, V2, rng, tol=1e-13, tries=60):
    """a random isometry V_3 that satisfies (F1) with V_1 and with V_2"""
    def f(x):
        V = (x[:8]+1j*x[8:]).reshape(4, 2); G = dagger(V)@V-I2; return np.r_[G.real.ravel(), G.imag.ravel(), residual_F1(V1, V), residual_F1(V2, V)]
    for _ in range(tries):
        a = np.linalg.qr(rng.normal(size=(4, 2))+1j*rng.normal(size=(4, 2)))[0]; x = np.r_[a.real.ravel(), a.imag.ravel()]
        r = least_squares(f, x, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=200)
        if abs(r.fun).max() < tol: return (r.x[:8]+1j*r.x[8:]).reshape(4, 2)
    return None

# --- Lambda^2 C^4 and R^6 (Section 7) ---
def wedge(z, y): return (np.kron(z, y)-np.kron(y, z))/np.sqrt(2)
def six_basis(f):
    """orthonormal basis of R^6 made from an orthonormal basis f (columns) of C^4 with determinant 1"""
    w = lambda j, k: wedge(f[:, j], f[:, k]); r = np.sqrt(2)
    return np.array([(w(0, 1)+w(2, 3))/r, 1j*(w(0, 1)-w(2, 3))/r, (w(0, 2)-w(1, 3))/r, 1j*(w(0, 2)+w(1, 3))/r, (w(0, 3)+w(1, 2))/r, 1j*(w(0, 3)-w(1, 2))/r]).T
B6 = six_basis(I4.astype(complex))
def w6(V): return dagger(B6)@np.kron(V, V)@OMEGA                 # coordinates of w_k in R^6 x C
def Lam(U): return dagger(B6)@np.kron(U, U)@B6                   # the action of U in SU(4) on R^6

def swap(Vj, Vk):
    """the matrix U_jk of Lemma 7.1"""
    phi = pair(Vj, Vk)[0]; V = np.exp(-1j*phi)*Vk; A = np.hstack([Vj, V]); return np.hstack([V, Vj])@np.linalg.inv(A)

def axes(Vj, Vk):
    """orthonormal basis a, b of the real plane E with |(w_j,a)|^2 = |(w_j,b)|^2 = 1/6 (Lemma 7.1)"""
    M = Lam(swap(Vj, Vk)); ev, X = np.linalg.eigh((M.real+M.real.T)/2); E = X[:, -2:]; u = E.T@w6(Vj); c = np.array([abs(u[0])**2-abs(u[1])**2, 2*(u[0]*u[1].conjugate()).real])
    psi = .5*np.arctan2(c[1], c[0])+np.pi/4; a = E@np.array([np.cos(psi), np.sin(psi)]); b = E@np.array([-np.sin(psi), np.cos(psi)]); return a, b

# --- complete systems of 16 planes that satisfy (F1), (F3)-(F5) ---
PAULI16 = [np.kron(a, b) for a in [I2.astype(complex)]+SIG for b in [I2.astype(complex)]+SIG]
def null_vector(rng, groups=None):
    """angles gamma_1..gamma_6 with sum e^{2 i gamma_j} = 0; groups: list of index lists with equal values"""
    groups = groups or [[j] for j in range(6)]; m = np.array([len(g) for g in groups])
    while True:
        x = rng.uniform(0, 2*np.pi, len(groups)); f = lambda x: [m@np.cos(x), m@np.sin(x)]; r = least_squares(f, x, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if abs(r.fun).max() < 1e-14:
            z = np.zeros(6)
            for g, v in zip(groups, r.x):
                for j in g: z[j] = v/2
            return z
def isometry_from_null(w):
    """an isometry V with w6(V) proportional to the unit null vector w in C^6"""
    M = (B6@w).reshape(4, 4); u, s, vh = np.linalg.svd(M); V = u[:, :2]; return V
def pauli_system(rng, groups=None):
    ga = null_vector(rng, groups); w = np.exp(1j*ga)/np.sqrt(6)      # the vectors B6 are the joint eigenvectors of the 16 Pauli matrices, up to signs
    V = isometry_from_null(PAULI_BASIS@w); return [s@V for s in PAULI16]
def _joint():
    M = sum(c*Lam(s*np.linalg.det(s)**(-.25)).real for s, c in zip(PAULI16[1:], np.random.default_rng(1).normal(size=15))); return np.linalg.eigh((M+M.T)/2)[1]
PAULI_BASIS = _joint()
def bases_system(rng):
    """t = 0: planes span(e_i, f_j) for two bases that are unbiased; f = e.H/2 with a complex Hadamard matrix H of order 4"""
    a = np.exp(1j*rng.uniform(0, 2*np.pi)); H = np.array([[1, 1, 1, 1], [1, a, -1, -a], [1, -1, 1, -1], [1, -a, -1, a]])/2
    xi, eta = np.array([1, 0]), np.array([.5, np.sqrt(.75)]); T = np.linalg.inv(np.stack([xi, eta], 1)); out = []
    for i in range(4):
        for j in range(4): e, f = I4[:, i].astype(complex), H[:, j].astype(complex); f = f*abs(f[i])/f[i]; out.append(np.stack([e, f], 1)@T)
    return out

def real_axes(u):
    """orthonormal real vectors a, b and unit numbers p, q with u = (p a+q b)/sqrt(6), for |u|^2 = 1/3 and (u,u) != 0"""
    g = np.angle(u@u)/2; v = u*np.exp(-1j*g); x, y = v.real, v.imag; a0 = x/np.linalg.norm(x); b0 = y/np.linalg.norm(y)
    a, b = (a0+b0)/np.sqrt(2), (a0-b0)/np.sqrt(2); return a, b, np.sqrt(6)*(u@a), np.sqrt(6)*(u@b)
