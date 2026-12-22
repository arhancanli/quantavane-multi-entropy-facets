"""Test of the lifting theorem from 6 to 7 labels (876 coordinates).  Needs numpy.
usage: python3 lift7.py CLASS [SECONDS]     CLASS = 1, 2, 3, 4, 5 or all     SECONDS (default 100) per class
The purifier O is split in two.  Only graphs built as in steps 1 and 2 of the proof are used, starting from sums of the tight six-label graphs of
lift_graphs_<CLASS>.json (201 independent tight graphs in which at most one internal vertex touches O, so that the graphs built stay trees).
Every graph is checked to be tight.  The rank must reach 875; then the only relation left is the lifted inequality itself, which is checked too."""
import sys,os,json,time,numpy as np
from mecone import *
if not __debug__: sys.exit('the checks are assert statements: do not run with python -O')
if len(sys.argv)<2 or sys.argv[1] not in ('1','2','3','4','5','all'): sys.exit('usage: python3 lift7.py CLASS [SECONDS]     CLASS = 1, 2, 3, 4, 5 or all')
DIR=os.path.dirname(os.path.abspath(__file__)); T=float(sys.argv[2]) if len(sys.argv)>2 else 100.; n=7; C=Cone(n); C6=Cone(6)
def run(a):
    rng=np.random.default_rng(7); d=json.load(open(os.path.join(DIR,f'lift_graphs_{a}.json')))
    e=np.zeros(C.D,np.int64)
    for k,c in d['ineq'].items(): e[C.cut(['ABCDE'.index(ch) for ch in k])]+=c        # labels 5 and 6 are the two halves of the purifier
    N=np.eye(C.D,dtype=np.int64); t0=time.time(); G=d['graphs']; used={}
    def feed(par,legs,t,tag):
        """N = basis (columns) of all relations mod P that hold on every graph fed so far; D - columns(N) = rank"""
        nonlocal N
        S=C.tree(par,legs,t); assert (S@e==0).all()
        for j in range(len(S)):
            if N.shape[1]==1: break
            x=(S[j]@N)%P; nz=np.nonzero(x)[0]
            if len(nz)==0: continue
            q=int(nz[0]); col=N[:,q]*pow(int(x[q]),P-2,P)%P; nz=nz[1:]
            N[:,nz]=(N[:,nz]-(col[:,None]*x[None,nz])%P)%P; N=np.delete(N,q,1); used[tag]=used.get(tag,0)+1
        if N.shape[1]==1:                                # the only relation left is the inequality itself
            z=int(np.nonzero(e)[0][0]); assert ((N[:,0]*int(e[z])-e*int(N[z,0]))%P==0).all()
    # a glued sum of m certificate graphs is a tree only if n is a cut vertex: put N=vertex 0, and every summand tree hangs on N by an edge as heavy as its own label-5 leg.
    while time.time()-t0<T and N.shape[1]>1:
        m=int(rng.integers(1,4)); pick=[G[int(i)] for i in rng.integers(0,len(G),m)]; mult=rng.integers(1,4,m)
        # root N; each piece: need all its edges to label 5 to go to N, so use pieces where at most one internal vertex touches label 5
        par=[0]; L=[np.zeros(7,np.int64)]; t=[0]; ok=True
        for g,q in zip(pick,mult):
            k=len(g['par']); touch=[v for v in range(k) if g['legs'][v][5]>0]
            if len(touch)>1: ok=False; break
            root=touch[0] if touch else 0; order=[root]+[v for v in range(k) if v!=root]; adj={v:{} for v in range(k)}
            for v in range(1,k): adj[v][g['par'][v]]=g['t'][v]; adj[g['par'][v]][v]=g['t'][v]
            pos={}; stack=[(root,0,g['legs'][root][5])]
            while stack:
                v,p,w=stack.pop(); pos[v]=len(par); par.append(p); l=np.zeros(7,np.int64); l[:5]=np.array(g['legs'][v][:5])*q; L.append(l); t.append(int(w*q))
                stack+= [(u,pos[v],w2) for u,w2 in adj[v].items() if u not in pos]
        if not ok or len(par)>7: continue
        L=np.array(L); K=int(L.sum()+sum(t)); B=150
        # step 1: weights c+u and c on the two halves of the purifier
        M=L.copy()[:,:6]; M[0,5]=10**5; sn=int(C6.tree(par,M[None],np.array([t]))[0][C6.cut([5])])
        s=np.arange(-sn-1,sn+2); s=s if len(s)<=B else np.sort(rng.choice(s,B,replace=False)); B1=len(s); c=2*K+2
        LL=np.repeat(L[None],B1,0); LL[:,0,5]=c+s; LL[:,0,6]=c; feed(par,LL,np.repeat(np.array([t]),B1,0),'step1')
        if N.shape[1]==1: break
        # step 2: Bell pair (i,N) of weight beta, a+b=sigma
        beta=4*K+1; i=int(rng.integers(0,5)); L2=L.copy(); L2[0,i]+=beta
        # sigma = min cut of N against the other labels, from the 6-label cone
        M=L2.copy()[:,:6]; M[0,5]=10**5; sig=int(C6.tree(par,M[None],np.array([t]))[0][C6.cut([5])])
        b=np.arange(0,min(sn+2,sig//2)); b=b if len(b)<=B else np.sort(rng.choice(b,B,replace=False))
        LL=np.repeat(L2[None],len(b),0); LL[:,0,6]=b; LL[:,0,5]=sig-b; feed(par,LL,np.repeat(np.array([t]),len(b),0),'step2')
    r=C.D-N.shape[1]; print('class',a,'rank at 7 labels',r,'of',C.D-1,'; independent graphs from the two steps',used,';',round(time.time()-t0,1),'s'); return r==C.D-1
ok=[run(a) for a in ([1,2,3,4,5] if sys.argv[1]=='all' else [int(sys.argv[1])])]
print('ALL RANKS 875 OF 875' if all(ok) else 'rank not reached; allow more time'); sys.exit(0 if all(ok) else 1)
