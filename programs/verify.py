"""Checker for Theorem 1 (b).  Standard library only; shares no code with the other programs.
usage: python3 verify.py CLASS [PRIME]     CLASS = 1, 2, 3, 4, 5 or all     PRIME (default 2147483647) is used for the rank
Reads cert_<CLASS>.json: an inequality e on six labels A, ..., E, O (O = purifier) and 201 weighted graphs.  Proves:
 (1) e >= 0 on every graph: a 0/1 contraction map with the right values at the six labels, checked on all neighbouring strings;
 (2) every listed graph satisfies e = 0, and one further graph satisfies e > 0;
 (3) the 201 vectors of entropies and multi-entropies (202 coordinates) are linearly independent (the rank mod a prime is at most the rank over Q).
Every multiway cut is found by complete enumeration: S(pi) = min over all maps a: internal vertices -> labels of the total weight between
labels in different blocks of pi (every assignment to blocks comes from an assignment to labels, for all pi at once)."""
import sys,os,json,itertools
if not __debug__: sys.exit('the checks are assert statements: do not run with python -O')
if len(sys.argv)<2 or sys.argv[1] not in ('1','2','3','4','5','all'): sys.exit('usage: python3 verify.py CLASS [PRIME]     CLASS = 1, 2, 3, 4, 5 or all')
DIR=os.path.dirname(os.path.abspath(__file__)); p=int(sys.argv[2]) if len(sys.argv)>2 else 2147483647; assert p>2 and all(p%q for q in range(2,int(p**.5)+2))
L='ABCDEO'; n=6
def setparts(xs):
    if not xs: yield []; return
    h,t=xs[0],xs[1:]
    for r in range(len(t)+1):
        for c in itertools.combinations(t,r):
            for q in setparts([x for x in t if x not in c]): yield [frozenset((h,)+c)]+q
parts=[frozenset(q) for q in setparts(list(L)) if len(q)>1]; assert len(parts)==202==len(set(parts))
pairs=list(itertools.combinations(L,2)); sep=[[k for k,(x,y) in enumerate(pairs) if not any(x in B and y in B for B in q)] for q in parts]
col={q:i for i,q in enumerate(parts)}
def check(a):
    d=json.load(open(os.path.join(DIR,f'cert_{a}.json')))
    e={}                                                  # e on the coordinates of two-block partitions
    for R,c in d['ineq'].items():
        k=col[frozenset([frozenset(R),frozenset(L)-frozenset(R)])]; assert k not in e; e[k]=c
    def vector(edges,k):                                  # vertices: letters, or integers 0..k-1 for internal ones
        best=[None]*202
        for asg in itertools.product(L,repeat=k):
            w=dict.fromkeys(pairs,0)
            for x,y,c in edges:
                x=asg[x] if type(x) is int else x; y=asg[y] if type(y) is int else y
                if x!=y: w[(x,y) if x<y else (y,x)]+=c
            w=[w[q] for q in pairs]
            for i,s in enumerate(sep):
                v=0
                for j in s: v+=w[j]
                if best[i] is None or v<best[i]: best[i]=v
        return best
    # (1) contraction map.  e = sum alpha S(I) - sum beta S(J); all regions written on the side without O, so O -> 0...0
    lhs=[(R,c) for R,c in d['ineq'].items() if c>0]; saved=os.path.join(DIR,f'map_{a}.json'); split=os.path.exists(saved)     # saved map: each copy of a right-hand region is its own bit
    rhs=[(R,-c) for R,c in d['ineq'].items() if c<0] if not split else [(R,1) for R,c in d['ineq'].items() if c<0 for _ in range(-c)]; assert all('O' not in R for R in d['ineq'])
    A=[c for R,c in lhs]; Bt=[c for R,c in rhs]; nl,nr=len(A),len(Bt)
    wd=lambda x,W: sum(W[i] for i in range(len(W)) if x>>i&1); WA=[wd(x,A) for x in range(1<<nl)]; WB=[wd(x,Bt) for x in range(1<<nr)]
    f={sum((l in R)<<i for i,(R,c) in enumerate(lhs)):sum((l in R)<<i for i,(R,c) in enumerate(rhs)) for l in L}; bd=dict(f); assert len(f)==6
    def solve():
        dom={}
        for x in range(1<<nl):
            if x not in f: dom[x]=[y for y in range(1<<nr) if all(WB[y^v]<=WA[x^u] for u,v in f.items())]
        while dom:
            x=min(dom,key=lambda z:(len(dom[z]),z)); D=dom.pop(x)
            if not D: return False
            y=min(D,key=lambda y:(sum(WB[y^v] for v in bd.values()),y)); f[x]=y
            for z in dom:
                r=WA[z^x]; dom[z]=[t for t in dom[z] if WB[t^y]<=r]
        return True
    if split:
        F=json.load(open(saved)); assert len(F)==1<<nl and all(type(y) is int and 0<=y<1<<nr for y in F) and all(F[u]==v for u,v in bd.items()); f=dict(enumerate(F)); ok=True
    else: ok=solve()
    assert ok
    if True:
        assert len(f)==1<<nl and all(f[u]==v for u,v in bd.items())
        for x in range(1<<nl):
            for i in range(nl): assert WB[f[x]^f[x^(1<<i)]]<=A[i]
    print('class',a,'terms',len(e),'contraction map on',1<<nl,'strings:', 'found and checked')
    # superbalance: zero on every Bell pair
    for x,y in pairs: assert sum(c for R,c in d['ineq'].items() if (x in R)!=(y in R))==0
    # (2), (3)
    piv=[]; rows=[]; mx=0; kk=0
    for g in d['graphs']:
        k=len(g['par']); ed=[(v,L[i],w) for v in range(k) for i,w in enumerate(g['legs'][v]) if w]+[(v,g['par'][v],g['t'][v]) for v in range(1,k) if g['t'][v]]
        assert all(type(c) is int and c>0 for _,_,c in ed); mx=max([mx]+[c for _,_,c in ed]); kk=max(k,kk)
        v=vector(ed,k); assert sum(c*v[i] for i,c in e.items())==0
        v=[x%p for x in v]
        for q,r in zip(piv,rows):
            if v[q]: t=v[q]; v=[(x-t*y)%p for x,y in zip(v,r)]
        q=next(i for i,x in enumerate(v) if x); t=pow(v[q],p-2,p); rows.append([x*t%p for x in v]); piv.append(q)
    pos=vector([(0,l,1) for l in L],1); pv=sum(c*pos[i] for i,c in e.items())
    if pv==0:
        for q in itertools.combinations(L,4):
            pv=max(pv,sum(c*x for x,c in [(vector([(0,l,1) for l in q],1)[i],c) for i,c in e.items()]))
    assert pv>0 and len(rows)==201
    print('  201 graphs, all with e = 0, at most',kk,'internal vertices, weights at most',mx,'; independent mod',p,'; a graph with e =',pv,'> 0.  facet: ACCEPTED')
for a in ([1,2,3,4,5] if sys.argv[1]=='all' else [int(sys.argv[1])]): check(a)
if sys.argv[1]=='all': print('ALL ACCEPTED')
