"""usage: python3 small.py      (needs numpy)
n = 3, 4: reproduces the cones of Ju and Zhao (arXiv 2606.15173, section 3) exactly.  (i) every orbit has a multicontraction map (found here, checked on neighbours);
(ii) extreme rays of the cone cut out by the inequalities (double description, integers); (iii) a graph for every ray."""
import itertools,time,numpy as np
from math import gcd
from functools import reduce
from mecone import *
def ineq(C,txt):
    v=[0]*C.D
    for tok in txt.split():
        c,p=tok.split('*'); v[C.part([['ABCD'.index(x) for x in b] for b in p.split(':')])]+=int(c)
    return v
def orbit(C,v):
    out=set()
    for g in itertools.permutations(range(C.n)):
        w=[0]*C.D
        for k,p in enumerate(C.parts):
            if v[k]: w[C.part([[g[i] for i in range(C.n) if p[i]==b] for b in range(max(p)+1)])]+=v[k]
        out.add(tuple(w))
    return out
def cmap(C,v):
    L=[(C.parts[k],c) for k,c in enumerate(v) if c>0]; R=[(C.parts[k],1) for k,c in enumerate(v) if c<0 for _ in range(-c)]
    X=list(itertools.product(*[range(max(p)+1) for p,c in L])); Y=list(itertools.product(*[range(max(p)+1) for p,c in R]))
    dx=lambda x,y: sum(c for a,b,(p,c) in zip(x,y,L) if a!=b); dy=lambda x,y: sum(c for a,b,(p,c) in zip(x,y,R) if a!=b)
    f={tuple(p[i] for p,c in L):tuple(p[i] for p,c in R) for i in range(C.n)}
    dom={x:[y for y in Y if all(dy(y,w)<=dx(x,u) for u,w in f.items())] for x in X if x not in f}
    def go(dom):
        if not dom: return True
        x=min(dom,key=lambda z:len(dom[z]))
        for y in dom[x]:
            nd={z:[t for t in D if dy(t,y)<=dx(z,x)] for z,D in dom.items() if z!=x}
            if all(nd.values()):
                f[x]=y
                if go(nd): return True
                del f[x]
        return False
    assert go(dom); assert len(f)==len(X) and all(dy(f[x],f[y])<=dx(x,y) for x in X for y in X); return len(X)
def rays(H,D):                                       # double description; needs D independent rows first
    H=[list(map(int,h)) for h in H]; r=Rank(D); base=[i for i,h in enumerate(H) if r.add(h)]; assert len(base)==D
    from fractions import Fraction as F
    M=[[F(x) for x in H[i]]+[F(int(j==k)) for k in range(D)] for j,i in enumerate(base)]
    for c in range(D):
        q=next(i for i in range(c,D) if M[i][c]); M[c],M[q]=M[q],M[c]; t=M[c][c]; M[c]=[x/t for x in M[c]]
        for i in range(D):
            if i!=c and M[i][c]: t=M[i][c]; M[i]=[x-t*y for x,y in zip(M[i],M[c])]
    def prim(v):
        m=reduce(lambda a,b:a*b//gcd(a,b),[x.denominator for x in v],1); v=[int(x*m) for x in v]; g=reduce(gcd,v); return tuple(x//g for x in v)
    R=[prim([M[i][D+j] for i in range(D)]) for j in range(D)]; done=list(base); dot=lambda h,v: sum(a*b for a,b in zip(h,v))
    Z=[frozenset(i for i in done if dot(H[i],v)==0) for v in R]
    for i in range(len(H)):
        if i in done: continue
        val=[dot(H[i],v) for v in R]; new=[]; NZ=[]
        for a in range(len(R)):
            if val[a]>=0: new.append(R[a]); NZ.append(Z[a]|({i} if val[a]==0 else set()))
        for a in range(len(R)):
            if val[a]<=0: continue
            for b in range(len(R)):
                if val[b]>=0: continue
                z=Z[a]&Z[b]
                if len(z)>=D-2 and not any(z<=Z[c] for c in range(len(R)) if c!=a and c!=b):
                    new.append(prim([F(val[a]*y-val[b]*x) for x,y in zip(R[a],R[b])])); NZ.append(z|{i})
        R,Z=new,NZ; done.append(i)
    return R
C3=Cone(3); C4=Cone(4); S3={'P':'1*B:AC 1*C:AB -1*A:B:C','K':'2*A:B:C -1*A:BC -1*B:AC -1*C:AB'}
S4={'P':'-1*AB:C:D 1*C:ABD 1*D:ABC','K':'2*AB:C:D -1*AB:CD -1*C:ABD -1*D:ABC','F1':'1*A:B:C:D -1*AD:B:C -1*A:BC:D 1*AD:BC',
'F2':'-1*A:B:C:D 1*AD:B:C 1*A:BD:C 1*A:B:CD -1*A:BCD -1*B:ACD -1*C:ABD','F3':'-1*A:B:C:D 1*AD:B:C 1*A:BC:D 1*AB:CD 1*AC:BD -1*A:BCD -1*B:ACD -1*C:ABD -1*D:ABC',
'F4':'2*A:B:C:D -1*AB:CD -1*AC:BD -1*AD:BC','F5':'3*A:B:C:D -1*AB:C:D -1*AC:B:D -1*AD:B:C -1*A:BCD'}
rng=np.random.default_rng(3)
for C,S in ((C3,S3),(C4,S4)):
    H=set(); o={}
    for k,t in S.items(): v=ineq(C,t); n=cmap(C,v); O=orbit(C,v); o[k]=(len(O),n); H|=O
    H=sorted(H); R=rays(H,C.D); need=set(R); t0=time.time()
    while need and time.time()-t0<8:
        k=int(rng.integers(1,3)); V=C.tree([0]*k,rng.integers(0,3,(200,k,C.n)),rng.integers(1,4,(200,k)))
        for v in V:
            g=reduce(gcd,map(int,v))
            if g: need.discard(tuple(int(x)//g for x in v))
    if need:                                         # the ninth orbit: graph R9 of the paper (centre joined to C twice, and to three vertices)
        v=C.tree([0,0,0,0],np.array([[[0,0,2,0],[1,1,0,0],[0,1,0,1],[1,0,0,1]]]),np.array([[0,1,1,1]]))[0]; print('R9 graph gives',tuple(map(int,v))); need.discard(tuple(map(int,v)))
    assert not need and (len(H),len(R))==((4,4) if C.n==3 else (27,49))
    print('n',C.n,'orbits {name:(size, cells of the map)}',o,'inequalities',len(H),'extreme rays',len(R),'without a graph',len(need))
v=ineq(C4,S4['F1']); w=ineq(C4,S4['F3']); mmi=ineq(C4,'1*AB:CD 1*AC:BD 1*AD:BC -1*A:BCD -1*B:ACD -1*C:ABD -1*D:ABC'); assert [a+b for a,b in zip(v,w)]==mmi; print('F_4.1 + F_4.3 = monogamy'); print('ALL CHECKS PASSED')
