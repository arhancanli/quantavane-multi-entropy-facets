"""Multi-entropy vectors of graphs whose internal vertices form a tree (exact integers), and ranks of faces.
Labels 0..n-1 (the last one is the purifier).  Coordinates: all set partitions of the labels with >= 2 blocks."""
import numpy as np
P=(1<<31)-1
def partitions(n):                                  # restricted growth strings
    out=[]
    def rec(s,m):
        if len(s)==n:
            if m>1: out.append(tuple(s))
            return
        for b in range(m+1): rec(s+[b],max(m,b+1))
    rec([],0); return out
class Cone:
    def __init__(s,n):
        s.n=n; s.parts=partitions(n); s.D=len(s.parts); s.ix={p:i for i,p in enumerate(s.parts)}
        M=np.zeros((s.D,n,n),np.int64)               # M[pi,b,i] = 1 if label i is not in block b ; missing block: big
        for k,p in enumerate(s.parts):
            for b in range(n):
                for i in range(n): M[k,b,i]=(p[i]!=b)
        s.M=M; s.big=np.array([[0 if b<=max(p) else 10**6 for b in range(n)] for p in s.parts],np.int64)
    def cut(s,I):                                    # coordinate of the bipartition I | rest
        p=[1 if i in I else 0 for i in range(s.n)]
        if p[0]==1: p=[1-x for x in p]
        return s.ix[tuple(p)]
    def part(s,blocks):                              # blocks: list of iterables of labels
        lab={}
        for b in blocks:
            for i in b: lab[i]=min(b)
        m={}; r=[]
        for i in range(s.n): r.append(m.setdefault(lab[i],len(m)))
        return s.ix[tuple(r)]
    def name(s,k,L='ABCDEFGH'):
        p=s.parts[k]; q=max(p)+1; return ':'.join(''.join((L[i] if i<s.n-1 else 'O') for i in range(s.n) if p[i]==b) for b in range(q))
    def tree(s,par,legs,t):
        """par[v]<v parent of internal vertex v; legs (B,k,n) ints; t (B,k) weight of edge v-par[v]. Returns (B,D)."""
        k=legs.shape[1]; c=[np.einsum('pbi,Bi->Bpb',s.M,legs[:,v])+s.big for v in range(k)]
        for v in range(k-1,0,-1): c[par[v]]=c[par[v]]+np.minimum(c[v],c[v].min(2,keepdims=True)+t[:,v,None,None])
        return c[0].min(2)
    def bells(s):
        R=[]
        for i in range(s.n):
            for j in range(i+1,s.n): R.append([int(p[i]!=p[j]) for p in s.parts])
        return np.array(R,np.int64)
class Rank:                                          # row space over GF(P); rank mod P <= rank over Q
    def __init__(s,D): s.B=np.zeros((0,D),np.int64); s.piv=[]
    def add(s,v):
        v=np.array(v,np.int64)%P
        if s.piv:
            co=v[s.piv].copy()
            for a in range(0,len(co),1):
                if co[a]: v=(v-co[a]*s.B[a])%P
        nz=np.nonzero(v)[0]
        if len(nz)==0: return False
        q=int(nz[0]); v=v*pow(int(v[q]),P-2,P)%P
        if len(s.piv):
            f=s.B[:,q].copy(); h=np.nonzero(f)[0]
            if len(h): s.B[h]=(s.B[h]-f[h,None]*v[None])%P
        s.B=np.vstack([s.B,v]); s.piv.append(q); return True
    def null(s):                                     # basis of relations phi with phi.v=0 (mod P), reduced form
        D=s.B.shape[1]; free=[j for j in range(D) if j not in set(s.piv)]; N=[]
        for j in free:
            x=np.zeros(D,np.int64); x[j]=1
            for a,q in enumerate(s.piv): x[q]=(-s.B[a,j])%P
            N.append(x)
        return N
