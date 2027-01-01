# orbits of the centre patterns (c_1..c_6) under translations and SL(2,5); triple products of the E's in the even space
import numpy as np, itertools
exec(open('red5.py').read().split("R=[U.T@E")[0].replace('print(','(lambda *a,**k:None)('))
F={(l,c):E(l,c) for l in L for c in range(5)}
print('triple products of E_l0:',sorted({np.round(np.trace(F[a,0]@F[b,0]@F[c,0]),6) for a,b,c in itertools.permutations(L,3)},key=lambda z:(z.real,z.imag)))
def norm(v):
    v=(v[0]%5,v[1]%5)
    for i,l in enumerate(L):
        for k in range(1,5):
            if ((k*l[0])%5,(k*l[1])%5)==v: return i,k
def act(M,c): # line l with centre function k->c k ; g=k l -> M g
    out=[0]*6
    for i,l in enumerate(L):
        j,k=norm((M[0]*l[0]+M[1]*l[1],M[2]*l[0]+M[3]*l[1])); out[j]=(c[i]*pow(k,-1,5))%5
    return tuple(out)
def tr(p,c): return tuple((ci+p[0]*l[1]-p[1]*l[0])%5 for l,ci in zip(L,c))
gens=[lambda c:act((1,1,0,1),c),lambda c:act((1,0,1,1),c),lambda c:act((2,0,0,1),c),lambda c:tr((1,0),c),lambda c:tr((0,1),c)]
left=set(itertools.product(range(5),repeat=6))
while left:
    s=min(left); orb={s}; st=[s]
    while st:
        c=st.pop()
        for g in gens:
            q=g(c)
            if q not in orb: orb.add(q); st.append(q)
    print('orbit of',s,'size',len(orb)); left-=orb
