"""Second, separately written program for Theorem 1 (b), (c).  Needs numpy.  It shares no code or graphs with the other programs: the
inequalities are typed in again, the graphs are its own random graphs, multiway cuts come from messages on trees and are recomputed by enumeration.
usage: python3 independent_check.py CLASS [LABEL] [SECONDS]
CLASS = 1..5 (the five inequalities), M1, M2 (monogamy), S (subadditivity).  Six labels: rank of the tight vectors, 201 needed for a facet.
LABEL = A..E or O (the purifier): also split this label in two and compute the rank at seven labels, 875 needed for a facet.
SECONDS = time limit of each stage (default 60; for M1, M2, S use 8, their rank stays below 201)."""
import sys,time,itertools,json,os
import numpy as np
import itertools, numpy as np
def partitions(n):
    out=[]
    def r(i,a,k):
        if i==n:
            if k>1: out.append(tuple(a))
            return
        for c in range(k+1): r(i+1,a+[c],max(k,c+1))
    r(0,[],0); return out
class Cone:
    def __init__(s,n):
        s.n=n; s.P=partitions(n); s.D=len(s.P); s.ix={p:i for i,p in enumerate(s.P)}
        A=np.array(s.P); s.M=(A[:,None,:]==np.arange(n)[None,:,None]).astype(np.int32)   # partition, block, label
        s.sep=np.array([[p[i]!=p[j] for i in range(n) for j in range(i+1,n)] for p in s.P],dtype=np.int32)
        s.pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    def two(s,m):                                   # index of the bipartition given by a bit mask of labels
        a=[m>>i&1 for i in range(s.n)]; f=a[0]; return s.ix[tuple(x^f for x in a)]
    def func(s,d):
        v=np.zeros(s.D,dtype=np.int64)
        for m,c in d.items(): v[s.two(m)]+=c
        return v
    def cuts(s,legs,par,t,bb=None,rows=None):
        """legs (N,m,n); par[v]<v parent of internal vertex v (par[0] unused); t (N,m) weight of edge v-par[v]; bb (N,pairs)."""
        M=s.M if rows is None else s.M[rows]
        N,m,n=legs.shape; tot=legs.sum(2)
        c=tot[:,:,None,None]-np.einsum('gvl,pkl->gvpk',legs,M,optimize=True)
        for v in range(m-1,0,-1):
            msg=np.minimum(c[:,v],c[:,v].min(2,keepdims=True)+t[:,v][:,None,None]); c[:,par[v]]+=msg
        S=c[:,0].min(2)
        if bb is not None: S=S+bb@(s.sep if rows is None else s.sep[rows]).T
        return S
    def brute(s,legs,par,t,bb=None):                # one graph, plain definition: all assignments of internal vertices to blocks
        m,n=legs.shape; o=[]
        for p in s.P:
            a=np.array(list(itertools.product(range(max(p)+1),repeat=m))); q=np.array(p)
            w=sum(int(legs[v,l])*(a[:,v]!=q[l]) for v in range(m) for l in range(n))+sum(int(t[v])*(a[:,v]!=a[:,par[v]]) for v in range(1,m)); best=int(np.min(w))
            if bb is not None: best+=sum(int(bb[q]) for q,(i,j) in enumerate(s.pairs) if p[i]!=p[j])
            o.append(best)
        return np.array(o)
p=134217689
assert all(p%q for q in range(2,11586))              # prime: 11586^2 > p
class Rank:
    def __init__(s,D): s.B=np.zeros((0,D),dtype=np.int64); s.piv=[]
    def add(s,v):                                    # returns True when v is independent of the previous ones mod p (so over Q)
        v=np.asarray(v,dtype=np.int64)%p
        if s.piv: v=(v-v[s.piv]@s.B)%p               # reduced basis; |sum| < 512*2^54 is safe up to 511 rows, larger bases are done in blocks
        nz=np.flatnonzero(v)
        if not len(nz): return False
        j=int(nz[0]); v=v*pow(int(v[j]),p-2,p)%p
        if s.piv: s.B=(s.B-s.B[:,[j]]*v[None,:])%p
        s.B=np.vstack([s.B,v[None]]); s.piv.append(j); return True
    def new(s,V):                                    # batch: rows of V not in the span
        V=np.asarray(V,dtype=np.int64)%p
        if not s.piv: return V
        R=V.copy()
        for a in range(0,len(s.piv),256): R=(R-(V[:,s.piv[a:a+256]]@s.B[a:a+256])%p)%p
        return R
R='ABCDE'
def ms(s): return sum(1<<R.index(c) for c in s)
INEQ={
'1':("ABC BCD CDE DEA EAB","AB BC CD DE EA ABCDE"),
'3':("2ABC ABD ABE ACD ADE BCE BDE","AB ABCD ABCE ABDE AC AD BC BE DE"),
'4':("ABE ABC ABD ACD ACE ADE BCE BDE CDE","AB ABCE ABDE AC ACDE AD BCD BE CE DE"),
'2':("ABC ABD ABE ACD ACE BC DE","AB ABCD ABCE AC ADE B C D E"),
'5':("3ABC 3ABD 3ACE ABE ACD ADE BCD BCE BDE CDE","2AB 2ABCD 2ABCE 2AC 2BD 2CE ABDE ACDE AD AE BC DE"),
# for comparison: the two classes of monogamy and subadditivity
'M1':("AB AC BC","A B C ABC"),
'M2':("AB ACD BCD","A B CD ABCD"),
'S':("A B","AB")}
def side(t):
    o=[]
    for w in t.split():
        c=1
        if w[0].isdigit(): c=int(w[0]); w=w[1:]
        o.append((c,ms(w)))
    return o
def canon(m): return m if not m>>5&1 else 63^m      # 6 labels, bit 5 = purifier
def vec(name):
    l,r=map(side,INEQ[name]); d={}
    for s,q in ((1,l),(-1,r)):
        for c,m in q: d[m]=d.get(m,0)+s*c
    return d
def act(d,p):
    o={}
    for m,c in d.items():
        k=sum(1<<p[i] for i in range(6) if m>>i&1); o[canon(k)]=c
    return tuple(sorted(o.items()))
def same_class(name):                                # is the inequality typed here the one of cert_<name>.json, up to a relabelling?
    d=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'cert_%s.json'%name)))['ineq']
    k=tuple(sorted((canon(ms(s)),c) for s,c in d.items())); return any(act(vec(name),q)==k for q in itertools.permutations(range(6)))
def rank6(name,T,seed):
    rng=np.random.default_rng(seed)
    C=Cone(6); e=C.func(vec(name)); assert C.D==202
    sup=np.flatnonzero(e); es=e[sup]
    # the fast routine against the plain definition, on random trees with 1 to 3 internal vertices and boundary edges
    for m in (1,2,3):
        for _ in range(3):
            L=rng.integers(0,6,(m,6)); par=[0]+[int(rng.integers(0,v)) for v in range(1,m)]; t=rng.integers(0,9,m); b=rng.integers(0,3,15)
            assert (C.cuts(L[None],par,t[None],b[None])[0]==C.brute(L,par,t,b)).all()
    R=Rank(202); keep=[]; t0=time.time(); tried=tight=0; posmax=0; neg=0
    for q in range(15):                                   # Bell pairs
        b=np.zeros((1,15),dtype=int); b[0,q]=1; v=b@C.sep.T; 
        if (v@e==0).all() and R.add(v[0]): keep.append({'bell':q})
    hist={}
    while time.time()-t0<T and len(R.piv)<201:
        m=int(rng.choice([1,2,2,2,3])); N=400; w=int(rng.integers(2,8))
        L=rng.integers(0,w,(N,m,6))*(rng.random((N,m,6))<rng.uniform(.4,1)); par=[0]+[int(rng.integers(0,v)) for v in range(1,m)]; t=rng.integers(1,2*w+2,(N,m))
        val=C.cuts(L,par,t,None,sup)@es; tried+=N; neg+=int((val<0).sum()); posmax=max(posmax,int(val.max()))
        g=np.flatnonzero(val==0); tight+=len(g)
        if len(g)>120: g=g[:120]
        if not len(g): continue
        V=C.cuts(L[g],par,t[g]); W=R.new(V)
        for i in np.flatnonzero(W.any(1)):
            if R.add(V[i]): keep.append({'legs':L[g[i]].tolist(),'par':par,'t':t[g[i]].tolist()}); hist[m]=hist.get(m,0)+1
    # final re-check: plain definition, exact tightness, rank from scratch
    R2=Rank(202)
    for k in keep:
        if 'bell' in k: v=C.sep[:,k['bell']].astype(np.int64)
        else: v=C.brute(np.array(k['legs']),k['par'],k['t'])
        assert int(v@e)==0; assert R2.add(v)
    print('class',name,'| random graphs',tried,', tight',tight,', with e < 0:',neg,'| rank of the tight vectors',len(R2.piv),'of 201 | internal vertices',hist,'| %.1fs'%(time.time()-t0)); assert neg==0
    return len(R2.piv),keep
def rank7(name,lab,T,seed,keep):
    rng=np.random.default_rng(seed); C6=Cone(6); C=Cone(7); D=C.D; M=C.M; assert D==876
    d={}
    for m,c in vec(name).items():
        if m>>lab&1: m|=64
        d[m]=d.get(m,0)+c
    e=C.func(d); sup=np.flatnonzero(e)
    tog=[C.ix[q+(q[lab],)] for q in C6.P]                 # partitions of 7 labels with the two new labels together
    G=[k for k in keep if 'legs' in k]
    B=np.zeros((D,D),dtype=np.int64); piv=[]; r=0; t0=time.time(); tried=0; lem=0
    def red(V):
        V=V%p; c=V[:,piv]; R=V
        for a in range(0,r,256): R=(R-(c[:,a:a+256]@B[a:min(a+256,r)])%p)%p
        return R
    def add(v):
        nonlocal r
        v=red(v[None])[0]; nz=np.flatnonzero(v)
        if not len(nz): return False
        j=int(nz[0]); v=v*pow(int(v[j]),p-2,p)%p; f=B[:r,j].copy()
        for a in range(0,r,128): B[a:min(a+128,r)]=(B[a:min(a+128,r)]-f[a:min(a+128,r),None]*v[None,:])%p
        B[r]=v; piv.append(j); r+=1; return True
    def hub(parts,hl,A):
        """parts: list of (legs m x 7, par, t, hubweights m); hl: legs of the hub on the 7 labels; A: K x 2 weights of the hub on (lab, 7th label).
        Conditions on the block h of the hub; the rest is a forest."""
        best=None
        for h in range(7):
            s=np.zeros(D,dtype=np.int64)
            for L,par,t,w in parts:
                c=L.sum(1)[:,None,None]+w[:,None,None]-np.einsum('vl,pkl->vpk',L,M); c[:,:,h]-=w[:,None]
                for v in range(len(L)-1,0,-1): c[par[v]]+=np.minimum(c[v],c[v].min(1,keepdims=True)+t[v])
                s+=c[0].min(1)
            s+=hl.sum()-M[:,h,:]@hl
            S=s[None]+A[:,[0]]*(1-M[:,h,lab])[None]+A[:,[1]]*(1-M[:,h,6])[None]
            best=S if best is None else np.minimum(best,S)
        return best
    for q in range(len(C.pairs)): add(C.sep[:,q].astype(np.int64))
    bells=r
    while r<875 and time.time()-t0<T:
        k=int(rng.integers(1,8)); parts=[]; old=np.zeros(C6.D,dtype=np.int64); hl=np.zeros(7,dtype=np.int64)
        for i in rng.choice(len(G),k,replace=False):
            g=G[i]; w=int(rng.integers(1,12)); L=w*np.array(g['legs'],dtype=np.int64); t=w*np.array(g['t'],dtype=np.int64)
            old+=C6.cuts(L[None],g['par'],t[None])[0]
            L7=np.zeros((len(L),7),dtype=np.int64); L7[:,:6]=L; hw=L7[:,lab].copy(); L7[:,lab]=0; parts.append((L7,g['par'],t,hw))
        for j in range(6):
            if j!=lab and rng.random()<.3:
                w=int(rng.choice([rng.integers(1,20),rng.integers(200,2000)])); hl[j]=w
                old+=w*C6.sep[:,C6.pairs.index((min(j,lab),max(j,lab)))]
        s=int(old[C6.two(1<<lab)]); N=14
        if s==0: continue
        if rng.random()<.5: b=rng.integers(1,s+1,N); a=s-b
        else: b=np.full(N,2*s); a=b+rng.integers(-s,s+1,N)
        S=hub(parts,hl,np.stack([a,b],1)); tried+=N
        assert (S[:,tog]==old).all(); lem+=N               # absorption lemma, all 202 coordinates
        assert (S@e==0).all()                              # tight
        W=red(S)
        for i in np.flatnonzero(W.any(1)): add(S[i])
    print('class',name,'with label','ABCDEO'[lab],'split | graphs',tried,', all tight, absorption lemma checked on',lem,'| rank at 7 labels',r,'of 875 | %.1fs'%(time.time()-t0))
    return r
if __name__=='__main__':
    if len(sys.argv)<2 or sys.argv[1] not in INEQ: sys.exit(__doc__)
    name=sys.argv[1]; rest=sys.argv[2:]; lab=None
    if rest and rest[0] in 'ABCDEO': lab='ABCDEO'.index(rest.pop(0))
    T=float(rest[0]) if rest else 60.
    if name in '12345': assert same_class(name); print('class',name,'agrees with cert_%s.json up to a relabelling'%name)
    r,keep=rank6(name,T,1)
    if lab is not None and r==201: assert rank7(name,lab,T,1,keep)==875; print('FACET AT 6 AND 7 LABELS')
    elif r==201: print('FACET')
