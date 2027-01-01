import numpy as np, itertools
r=np.random.default_rng(1); ip=np.vdot; err={}
def rec(k,v): err[k]=max(err.get(k,0),float(np.max(np.abs(v))))
cr=lambda *s:r.normal(size=s)+1j*r.normal(size=s)
def test(d,t,ops,x,y):
    x=x/np.linalg.norm(x); y=y/np.linalg.norm(y); X=[D@x for D in ops]; Y=[D@y for D in ops]
    ph=ip(y,x); nu=np.sqrt((1+t*d)/(d+t)); Y=[v*(ph/abs(ph)) for v in Y]
    rec('normal',ip(Y[3],X[3])-nu)
    P=[np.outer(v,v.conj()) for v in Y]; u,v=cr(d),cr(d); I=np.eye(d)
    rec('two1',sum(ip(u,a)*ip(a,v) for a in X)-d*ip(u,v))
    rec('two2',(d+t)*sum(ip(u,a)*ip(a,v)*p for a,p in zip(X,P))-d*(ip(u,v)*I+t*np.outer(v,u.conj())))
    for j,l in itertools.permutations(range(len(X)),2):
        a=ip(X[j],X[l]); rec('direction',a-np.conj(a)*(d+t)*ip(X[j],Y[l])*ip(Y[j],X[l]))
w=np.exp(2j*np.pi/3); S=np.roll(np.eye(3),1,0); Z=np.diag([1,w,w*w]); mp=np.linalg.matrix_power
for s in (-.7,-.6,-.3,-.1):
    tau=(1-s)*(1+s)*(1+2*s)/((s*s+2)*(3*s*s+4*s+2)); test(3,3*tau/(1-tau),[mp(S,a)@mp(Z,b) for a in range(3) for b in range(3)],np.array([s,1,1.]),np.array([-s,1+s,1+s]))
d=8; B=list(itertools.product((0,1),repeat=3)); ops=[]
for a in B:
    for b in B:
        M=np.zeros((8,8))
        for i,u in enumerate(B): M[B.index(tuple((p+q)%2 for p,q in zip(u,a))),i]=(-1)**np.dot(b,u)
        ops.append(M)
for h in (.3,1.,1.7,1.95):
    c=4-h*h; q=np.sqrt(c); xi=np.ones(8,complex); eta=xi.copy(); xi[0]=-1+h+1j*q; eta[0]=-1-h+1j*q
    tau=4*c/np.linalg.norm(xi)**2/np.linalg.norm(eta)**2; test(8,8*tau/(1-tau),ops,xi,eta)
print(err); err.clear()
def com(a,b): return a@b-b@a
for d in (4,5,6,7,9):
    U,_=np.linalg.qr(cr(d,d)); ph=np.exp(2j*np.pi*r.random(d)); V=U@np.diag(ph)@np.roll(np.eye(d),1,0)@U.conj().T
    b=lambda m:(mp(V,m) if m>=0 else mp(V.conj().T,-m))@U[:,0]
    ze=ip(b(0),b(d)); c=np.exp(1j*r.random()*6); E=np.outer(b(1),b(0).conj()); Q=c*V+(1-c)*E
    for R in range(2,d):
        l=d+1-R; rec('Ql b1',mp(Q,l)@b(1)-c**l*b(l+1)); rec('Ql br1',mp(Q,l)@b(R+1)-c**(l-1)*ze*b(2))
    for m in range(1,d):
        D=sum(np.outer(b(m-s),b(-s).conj()) for s in range(m)); rec('Q^m',mp(Q,m)-c**m*mp(V,m)-c**(m-1)*(1-c)*D); rec('diag D',[ip(U[:,i],D@U[:,i]) for i in range(d)])
        rec('tele',sum(mp(V,m-1-s)@(E-V)@mp(V,s) for s in range(m))-D+m*mp(V,m))
    be=np.exp(1j*r.random()*6); ep=be*b(d-1); si=1/(be*ze); S_=si*V; T=si*V@V; r1,r2=cr(2)
    rec('S',S_@ep-b(0)); rec('T',T@ep-b(1))
    N=-r1*com(np.outer(b(0),ep.conj()),T)-r2*com(S_,np.outer(b(1),ep.conj())); Rp=N-si**2*com(E,V@V)
    rec("R'e_i",Rp@b(0)-si**2*b(3)); rec("trace",np.trace(mp(V.conj().T,3)@Rp)); rec('jac',com(com(E,S_),T)-si**2*com(com(E,V@V),V))
print(err)
