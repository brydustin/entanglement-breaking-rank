"""Explicit decompositions for d=2 and d=3, every t in [-1/d,1]."""
import sympy as S, numpy as np
# ---- d=3, exact in s:  x=(s,1,1), y=(-s,1+s,1+s), orbit under X^a Z^b
s=S.symbols('s',real=True); w=S.exp(2*S.pi*S.I/3); w=S.Rational(-1,2)+S.sqrt(3)/2*S.I
x=[s,1,1]; y=[-s,1+s,1+s]
chi=lambda v,a,b: S.expand(sum(v[(j+a)%3]*v[j]*S.expand(w**(b*j)) for j in range(3)))
nx=sum(q**2 for q in x); ny=sum(q**2 for q in y)
tau=(1-s)*(1+2*s)*(1+s)/((s**2+2)*(3*s**2+4*s+2))
for a in range(3):
    for b in range(3):
        if (a,b)==(0,0): continue
        val=S.simplify(S.expand(chi(x,a,b)*S.conjugate(chi(y,a,b)))/(nx*ny)-tau); assert val==0,(a,b,val)
print("d=3: chi_x(g) conj(chi_y(g)) = tau(s) for all g != 0")
print("8 tau+1 numerator:",S.factor(S.numer(S.together(8*tau+1)))); print("1-4 tau numerator:",S.factor(S.numer(S.together(1-4*tau))))
crit=[r for r in S.Poly(S.numer(S.together(S.diff(tau,s))),s).nroots() if abs(S.im(r))<1e-12]; print("critical points of tau:",crit)
def check(d,xf,yf,t,Ws):
    F=np.eye(d*d).reshape(d,d,d,d).transpose(0,1,3,2).reshape(d*d,d*d); M=0; wgt=(d+t)/d
    xf=xf/np.linalg.norm(xf); yf=yf/np.linalg.norm(yf)
    for W in Ws: z=np.kron(W@xf,W@yf); M=M+wgt*np.outer(z,z.conj())
    return np.linalg.norm(M-np.eye(d*d)-t*F)
def weyl(d):
    X=np.roll(np.eye(d),1,0); Z=np.diag(np.exp(2j*np.pi*np.arange(d)/d)); return [np.linalg.matrix_power(X,a)@np.linalg.matrix_power(Z,b) for a in range(d) for b in range(d)]
e=0; ts=[]
for sv in np.linspace(1-np.sqrt(3),0,40):
    ta=float(tau.subs(s,sv)); t=3*ta/(1-ta); ts.append(t); e=max(e,check(3,np.array([sv,1,1.]),np.array([-sv,1+sv,1+sv]),t,weyl(3)))
print("d=3 max error",e,"t from",ts[0],"to",ts[-1],"monotone",all(np.diff(ts)>-1e-12))
# ---- d=2: Bloch vectors r, r' with r_i r'_i = tau
paulis=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
def ket(r): M=(np.eye(2)+sum(q*P for q,P in zip(r,paulis)))/2; ww,V=np.linalg.eigh(M); return V[:,1]
e=0
for t in np.linspace(-0.5,1,31):
    ta=t/(2+t); # r=(u,u,v), 2u^2+v^2=1, tau^2(2/u^2+1/v^2)=1 ; with A=u^2: A(1-2A)=tau^2(2-3A)
    A=((1+3*ta**2)+np.sqrt(max(0,(1+3*ta**2)**2-16*ta**2)))/4; u=np.sqrt(A); v=np.sqrt(max(0,1-2*A))
    r1=np.array([u,u,v]); r2=np.array([ta/u,ta/u,ta/v if v>1e-12 else 1.0])
    e=max(e,check(2,ket(r1),ket(r2),t,weyl(2)))
print("d=2 max error",e)
