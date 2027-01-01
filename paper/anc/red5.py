# checks of the reduction for d=5: displacement operators, mutually unbiased bases, even subspace, icosahedron
import numpy as np, itertools
w=np.exp(2j*np.pi/5); X=np.roll(np.eye(5),1,0); Z=np.diag(w**np.arange(5)); mp=np.linalg.matrix_power
D=lambda a,b: w**((3*a*b)%5)*mp(X,a%5)@mp(Z,b%5)      # D_{-g}=D_g^*
print('D(-g)=D(g)^*',max(abs(D(-a,-b)-D(a,b).conj().T).max() for a in range(5) for b in range(5)))
L=[(1,b) for b in range(5)]+[(0,1)]
def E(l,c): return sum(w**(-k*c)*D(k*l[0],k*l[1]) for k in range(5))/5
P=np.eye(5)[:,[0,4,3,2,1]]; print('parity D P=P D^*',abs(P@D(1,2)@P-D(-1,-2)).max(),'  PE_l0=E_l0',max(abs(P@E(l,0)-E(l,0)).max() for l in L))
s2=2**-.5; U=np.array([[1,0,0,0,0],[0,s2,0,0,s2],[0,0,s2,s2,0]]).T
R=[U.T@E(l,0)@U for l in L]; print('E_l0 on even space real:',max(abs(r.imag).max() for r in R),' overlaps',sorted({round(np.trace(a@b).real,6) for a,b in itertools.combinations(R,2)}))
n=[]
for r in R: v,u=np.linalg.eigh(r.real); n.append(u[:,-1])
n=np.array(n); print('sum nn^T',np.round(n.T@n,6).tolist())
rng=np.random.default_rng(0); x=rng.normal(size=3)+1j*rng.normal(size=3); x/=np.linalg.norm(x); xx=U@x; S=1j*np.cross(x,x.conj()); S=S.real
for i,l in enumerate(L):
    a=[(xx.conj()@D(k*l[0],k*l[1])@xx).real for k in (1,2)]; A=5*abs(n[i]@x)**2-1; B=5**.5*(n[i]@S); print(l,np.round(a,6),'formula',np.round([(A+B)/4,(A-B)/4],6))
# A2: consistency of the centres c_l. Q = 2 sum s_l E_l + (2/5)(1-sum s) I, Q^2=Q: linear algebra in the 28 monomials
Es={(i,c):E(l,c) for i,l in enumerate(L) for c in range(5)}
mons=[(i,j) for i in range(6) for j in range(i,6)]
def test(c):
    F=[2*Es[i,c[i]]-.4*np.eye(5) for i in range(6)]; K=.4*np.eye(5); cols=[]
    for i,j in mons: cols.append(F[i]@F[i] if i==j else F[i]@F[j]+F[j]@F[i])
    for i in range(6): cols.append(2*.4*F[i]-F[i])
    cols.append(K@K-K); M=np.array([q.ravel() for q in cols]).T; M=np.r_[M.real,M.imag]; A,b=M[:,:-1],-M[:,-1]
    sol,res,rk,sv=np.linalg.lstsq(A,b,rcond=1e-9); return rk,np.linalg.norm(A@sol-b),sol
from collections import Counter
C=Counter(); G={}
for c in itertools.product(range(5),repeat=4):
    rk,r,sol=test((0,0)+c); 
    # is c a point? E_l centre c_l = [p,l]
    pt=any(all((p[0]*l[1]-p[1]*l[0]-ci)%5==0 for l,ci in zip(L,(0,0)+c)) for p in itertools.product(range(5),repeat=2))
    C[(pt,rk,round(r,4))]+=1; G.setdefault((pt,rk,round(r,4)),(c,sol))
for k,v in sorted(C.items()): print('point' if k[0] else 'no point','rank',k[1],'residual',k[2],'count',v,'example',G[k][0])
