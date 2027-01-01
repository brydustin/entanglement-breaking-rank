import sympy as sp, numpy as np
f,k=sp.symbols('f k',positive=True)
g=2*k-f; p=1-f; r=1-g; q2=f*g*(2-f)/(g-2); s2=f*g*(g-2)/(2-f)      # d=4k, q s = f g
n=p**2+q2+4*k-1; m=r**2+s2+4*k-1; D=2*k-1; c=f*g
print('identities:',[sp.simplify(z) for z in (q2*s2-c**2, (p**2+q2-1)*(r**2+s2-1)-4*c, (2*p+4*k-2)*(2*r+4*k-2)-4*c, (2*p-2)*(2*r-2)-4*c)])
tau=4*c/(n*m); t=sp.factor(sp.simplify(4*k*tau/(1-tau))); T=f*(2-f)*(2*k-f)*(2*k-2-f)/(4*(k-1)*(k-f)**2); print('t - formula:',sp.simplify(t-T))
tf=sp.lambdify((f,k),T); xs=np.linspace(0,2,200001)
for d in (8,16,32,64,128):
    v=tf(xs[:-1],d/4.); i=np.argmax(v); print('d=%d t_max=%.6f at f=%.4f, d*t_max=%.3f'%(d,v[i],xs[i],d*v[i]))
def check(N,fv):
    d=2**N; k=d/4; g=2*k-fv; q=(fv*g*(2-fv)/(g-2))**.5; s=fv*g/q; x=np.ones(d,complex);y=x.copy(); x[0]=1-fv+1j*q; y[0]=1-g+1j*s; x/=np.linalg.norm(x);y/=np.linalg.norm(y); t=tf(fv,k)
    I=np.arange(d); H=np.array([[(-1)**bin(a&b).count('1') for a in I] for b in I]); M=[]
    for a in I:
        for b in I: M.append(np.outer((H[b]*x)[I^a],((H[b]*y)[I^a]).conj()).ravel())
    M=np.array(M)*((d+t)/d)**.5; C=M.T@M.conj(); w=np.eye(d).ravel(); return t,abs(C-np.eye(d*d)-t*np.outer(w,w)).max()
for N,fv in ((3,.7),(4,.4),(4,1.1),(5,.9)): print('d=%d'%2**N,'t=%.4f, error of the full identity with d^2 terms %.1e'%check(N,fv))
