import sympy as sp, itertools, numpy as np
e,c=sp.symbols('e c',real=True)   # c = sqrt(4-e^2)
red=lambda p:sp.expand(sp.rem(sp.expand(p),c**2-4+e**2,c))
al=-1+e+sp.I*c; be=-1-e+sp.I*c
U=list(itertools.product((0,1),repeat=3)); ix={u:i for i,u in enumerate(U)}
x=[al]+[sp.Integer(1)]*7; y=[be]+[sp.Integer(1)]*7
n=red(sum(sp.expand(v*sp.conjugate(v)) for v in x)); m=red(sum(sp.expand(v*sp.conjugate(v)) for v in y)); print('norms^2',n,m)
bad=0; vals={}
for a in U:
    for b in U:
        def chi(v): return sum(sp.conjugate(v[ix[tuple((s+t)%2 for s,t in zip(u,a))]])*(-1)**sum(p*q for p,q in zip(b,u))*v[ix[u]] for u in U)
        p=red(sp.expand(chi(x)*sp.conjugate(chi(y))))
        if any(a) or any(b): bad+= sp.expand(p-4*(4-e**2))!=0
        vals[str(p)]=vals.get(str(p),0)+1
print('Paulis with wrong product',bad,vals); tau=sp.factor(4*(4-e**2)/(n*m)); t=sp.factor(sp.simplify(8*tau/(1-tau))); print('tau',tau,' t',t, ' dt/de',sp.factor(sp.diff(t,e)))
# independent check: full Choi identity with 64 explicit rank-one terms, and Phi_t on a random matrix
rng=np.random.default_rng(0)
for ev in (0,.3,1,1.7,2):
    cv=(4-ev*ev)**.5; X=np.array([-1+ev+1j*cv]+[1]*7);Y=np.array([-1-ev+1j*cv]+[1]*7); X/=np.linalg.norm(X);Y/=np.linalg.norm(Y); tv=float(t.subs(e,ev)); A=rng.normal(size=(8,8))+1j*rng.normal(size=(8,8)); S=0; C=0
    for a in U:
        for b in U:
            D=np.zeros((8,8))
            for u in U: D[ix[tuple((s+q)%2 for s,q in zip(u,a))],ix[u]]=(-1)**sum(p*q for p,q in zip(b,u))
            R=np.outer(D@X,(D@Y).conj())*((8+tv)/8)**.5; S=S+R@A@R.conj().T; C=C+np.outer(R.ravel(),R.ravel().conj())
    w=np.eye(8).ravel(); print('e=%.1f t=%.4f'%(ev,tv),'map error %.1e'%abs(S-np.trace(A)*np.eye(8)-tv*A).max(),'Choi error %.1e'%abs(C-np.eye(64)-tv*np.outer(w,w)).max())
