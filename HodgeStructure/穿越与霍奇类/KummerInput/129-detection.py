"""Simultaneous strict detections. All filtering and positivity tests use integers."""
from pathlib import Path
from collections import Counter
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O.")
f0=Path(__file__).resolve().parents[1]/'SpinAmplifier'
book={}
exec((f0/'kummer_packets.py').read_text(encoding='utf8'),book)
V=book['anisotropic']; F=book['points']; b=book['polar']
A=book['packet']()
P={i:book['masks'](A[i]) for i in V}
H={i:book['lift'](i,A[i]) for i in V}
st={i:book['words'][i]^(65535 if book['words'][i].bit_count()>8 else 0) for i in V}

def tr0(v,k,a,w,l,d):
    if k!=l:
        return 10-((P[v][a]&H[w][d]) if not k else (H[v][a]&P[w][d])).bit_count()//2
    if not k:return 6+(P[v][a]&P[w][d]).bit_count()
    return 22-(H[v][a]^H[w][d]).bit_count()//8

def coset(L,c):
    return frozenset(x^c for x in L)

L={}; Z={}
for i,j in combinations(V,2):
    s=frozenset(u^v for u,v in zip(A[i],A[j]))
    L[i,j]=L[j,i]=s
    assert len(s)==(16 if b(i,j) else 4)
    if len(s)==16:continue
    for u,v in ((i,j),(j,i)):
        t=frozenset(x for x in F if all(st[u]>>(x^k)&1==0 for k in s))
        assert len(t)==4 and t==coset(s,min(t))
        Z[u,v]=t

def predicted(i,ki,c,j,kj,d):
    if i==j:
        if ki==kj:return 22 if c==d else 6
        return 2 if st[i]>>(c^d)&1 else 10
    if b(i,j):return 7
    t=c^d^(min(Z[i,j]) if ki else 0)^(min(Z[j,i]) if kj else 0)
    return 10 if t in L[i,j] else 6


labels=[(v,k,c)for v in V for k in (0,1)for c in F]
assert all(predicted(*u,*v)==tr0(*u,*v) for u,v in combinations(labels,2))
def extend(s):
 if len(s)==7:return s
 for i in V:
    if (not s or i>s[-1])and all(b(i,j)for j in s):
        r=extend(s+[i])
        if r:return r
z=extend([])+[0]
edge={(a,c):z[a]^z[c]for a,c in combinations(range(8),2)}
assert len(set(edge.values()))==28 and all(b(edge[i],edge[j])==int(bool(set(i)&set(j))) for i,j in combinations(edge,2))
def canon(i):
 keys=[x for x in edge if not set(x)&set(i)]
 v=edge[i]
 return [[min(coset(L[v,edge[x]], (c^min(Z[v,edge[x]])) if k else c)) for x in keys]for k in (0,1) for c in F]
def profiles(i,m):
 Q=canon(i)
 d=set()
 for p in range((m+1)//2,min(3,m)+1):
    h=m-p
    for u in combinations(range(1,16),p-1):
        for v in combinations(range(16),h):
           l=(0,)+u
           e=2*(p*(p-1)+h*(h-1))+8*sum(st[edge[i]]>>(x^y)&1 for x in l for y in v)
           if e>=6*m:continue
           rows=[Q[x]for x in l]+[Q[16+y]for y in v]
           mat=tuple(tuple(sorted(Counter(v).values(),reverse=True))for v in zip(*rows))
           d.add((e,mat))
 return d

assert z==[12,22,27,39,41,53,58,0]
U=[None]+[profiles((0,1),m)for m in range(1,7)]
for m in range(1,7):
    t=U[m]
    for k in edge:
        assert profiles(k,m)==t
    # Relabeling the remaining six points preserves each list.
    E6=list(combinations(range(6),2))
    for a in range(5):
        pi=list(range(6));pi[a],pi[a+1]=pi[a+1],pi[a]
        order=[E6.index(tuple(sorted((pi[i],pi[j]))))for i,j in E6]
        assert all((e,tuple(row[j]for j in order)) in t for e,row in t)
print('PASS all label profiles and relabelings',[len(t)for t in U[1:]])
witness=[(22,1,4),(39,0,1),(39,0,5),(39,1,10),(39,1,14),
         (50,0,1),(50,0,5),(50,1,3),(50,1,7),
         (54,0,1),(54,0,5),(54,1,3),(54,1,7)]
ds=[13]+[8]*4+[8,5,5,8,8,5,8,5]
c=[n*(n+2)for n in ds]
delta=[sum((tr0(*v,*w)-10)*m for w,m in zip(witness,c))for v in witness]
assert len(set(witness))==13 and min(delta)>0
print('PASS 13 detections, values times six',delta)

from itertools import permutations,product
from functools import lru_cache
def canonical(n,e):
 C=[0]*n
 while True:
    s=[(C[i],tuple(sorted((m,C[a^b^i])for a,b,m in e if i==a or i==b)))for i in range(n)]
    V=sorted(set(s));N=[V.index(x)for x in s]
    if N==C:break
    C=N
 blocks=[[i for i in range(n)if C[i]==c]for c in range(len(set(C)))]
 best=None
 for p in product(*(permutations(B)for B in blocks)):
    pi=sum(p,())
    z=[None]*n
    for i,j in enumerate(pi):z[j]=i
    q=tuple(sorted((min(z[a],z[b]),max(z[a],z[b]),m)for a,b,m in e))
    if best is None or q<best:best=q
 return best
D=[0,36,18,9,6,3,2]
def pos(e):
 A=[[D[m] if i==j else -9*int(a==c or a==d or b==c or b==d)for j,(c,d,k) in enumerate(e)]for i,(a,b,m) in enumerate(e)]
 p=1
 for i in range(len(e)):
    q=A[i][i]
    if q<=0:return False
    for j in range(i+1,len(e)):
      for k in range(j,len(e)):
         z=q*A[j][k]-A[i][j]*A[i][k]
         assert z%p==0
         A[j][k]=z//p
    p=q
 return True
def generate():
 G={(2,((0,1,m),))for m in range(1,7)}
 allg=[]
 while G:
    allg+=list(G)
    H=set()
    for n,e in sorted(G):
        st=set((a,b)for a,b,m in e);cost=sum(m for a,b,m in e)
        if cost>=14:continue
        for a,b in combinations(range(min(n+1,8)),2):
            if (a,b)in st:continue
            for m in range(1,min(6,14-cost)+1):
                g=e+((a,b,m),)
                if not pos(g):break
                h=max(b+1,n)
                H.add((h,canonical(h,g)))
    G=H
 return sorted((n,sum(m for a,b,m in e),e)for n,e in allg)
C=generate()
def split(c=14,r=8,j=0):
 if not c:yield ();return
 for i in range(j,len(C)):
    n,h,e=C[i]
    if n>r:break
    if h>c:continue
    for p in split(c-h,r-n,i):yield (i,)+p

assert len(C)==18715
layers=list(split())
assert len(layers)==2486
print('PASS weighted support lists',len(C),len(layers))
def decode(l):
 e=[];o=0
 for i in l:
    n,m,g=C[i]
    e.extend((o+a,o+b,q)for a,b,q in g)
    o+=n
 return e
def key(a,b):
 x=[j for j in range(8)if j not in a]
 return list(combinations(x,2)).index(b)
def dotrow(p,q,m,n):return 4*(m*n-sum(x*y for x,y in zip(p,q)))
def compress(g):
 B=[]
 for i,(a,b,m)in enumerate(g):
    inds=[(j,key((a,b),(j1,j2))) for j,(j1,j2,q) in enumerate(g)if a not in(j1,j2) and b not in (j1,j2)]
    T=set()
    for e,C0 in U[m]:
        seq=[()]*len(g)
        for j,k in inds:seq[j]=C0[k]
        T.add((e,tuple(seq)))
    B.append(T)
 return B

def adjugate(A):
    # Fraction-free Gauss--Jordan. Positive pivots are leading principal minors.
    n=len(A)
    B=[row[:]+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    p=1
    for t in range(n):
        v=B[t][t]
        if v<=0:return None
        for i in range(n):
            if i==t:continue
            a=B[i][t]
            for j in range(2*n):
                r=v*B[i][j]-a*B[t][j]
                assert r%p==0
                B[i][j]=r//p
        p=v
    return p,[row[n:]for row in B]

def bound(B,g):
    n=len(g)
    A=[[0]*n for _ in range(n)]
    idx={}
    for i,b in enumerate(B):
        m=g[i][2]
        A[i][i]=12*m-2*min(e for e,h in b)
        for j in range(n):
            if i!=j:idx[i,j]=tuple(set(h[j]for e,h in b))
    for i,j in combinations(range(n),2):
        m=g[i][2];q=g[j][2]
        v=min(dotrow(y,z,m,q)for y in idx[i,j]for z in idx[j,i]) if idx[i,j]!=((),) else 3*m*q
        A[i][j]=A[j][i]=-v
    C=adjugate(A)
    return (A,idx,C) if C is not None else None

def filter_once(B,g):
    T=bound(B,g)
    if T is None:return []
    A,h,(den,adj)=T; D=[]
    for i,b in enumerate(B):
        m=g[i][2]
        if len(b)==1:D.append(b);continue
        nbr=[j for j in range(len(g))if i!=j]
        C=[[adj[i][i]*adj[u][v]-adj[i][u]*adj[i][v] for v in nbr]for u in nbr]
        rhs=adj[i][i]*den
        costs={}
        q=set()
        for e,seq in b:
            d=[]
            for j in nbr:
                if (j,seq[j])not in costs:
                    costs[j,seq[j]]=min(dotrow(seq[j],z,m,g[j][2])for z in h[j,i]) if seq[j] else -A[i][j]
                d.append(costs[j,seq[j]])
            if (12*m-2*e)*rhs>sum(v*sum(x*y for x,y in zip(row,d))for v,row in zip(d,C)):
                q.add((e,seq))
        if not q:return []
        D.append(q)
    return D
def filter_all(B,g):
    while B:
        D=filter_once(B,g)
        if D==B:return B
        B=D
    return []
cases=[]
counts=Counter()
for l in layers:
    g=decode(l)
    B=filter_all(compress(g),g)
    if B:
        counts[tuple(v[2]for v in g)]+=1
        for pick in product(*B):
            if bound([{p}for p in pick],g) is not None:cases.append((g,pick))
print('After propagation',len(counts),'cases',len(cases))
assert len(cases)==13
@lru_cache(None)
def opts(m,Q,i):
 if m==1:return [((0,0,0),)]
 nz=[k for k in range(len(Q))if i!=k]
 out=set()
 for mix in product(*(set(permutations([0]*Q[k][0]+[1]*(m-Q[k][0])))for k in nz)):
    rem=3-len(nz)
    for extra in (product((0,1),repeat=m) if rem else [()]):
       T=tuple(sorted(zip(*(mix+(extra,) if rem else mix))))
       if any(n>2 for n in Counter(T).values()):continue
       if sum(sum(x)%2 for x in T) not in [m//2,(m+1)//2]:continue
       out.add(T)
 return sorted(out)
def fit(s,R0):
 labels=[opts(m,R0[i][1],i)for i,m in enumerate(s)]
 assert all(labels)
 for mat in product(*labels):
    def xy(i,j,x):return x[j-(i<j)]
    W=[[0]*14 for _ in range(14)]
    base=sum(([(i,x)for x in T]for i,T in enumerate(mat)),[])
    pairs=[(i,j)for i,j in combinations(range(len(s)),2)if s[i]>0 and s[j]>0]
    for p,X in enumerate(base):
       i,x=X
       for q in range(p):
          j,y=base[q]
          if i==j:W[p][q]=W[q][p]=4*int((sum(x)-sum(y))%2==0)
    for shift in product((0,1),repeat=len(pairs)):
       for p,(i,x) in enumerate(base):
         for q in range(p):
          j,y=base[q]
          if i!=j:W[p][q]=W[q][p]=4*(xy(i,j,x)^xy(j,i,y)^shift[pairs.index((j,i))])
       assert adjugate([[12*int(i==j)-W[i][j]for j in range(14)]for i in range(14)]) is None

for g,R0 in cases:
    assert len(g) in (3,4) and len({x for a,b,m in g for x in (a,b)})==2*len(g)
    for i,(a,b,m) in enumerate(g):
        v=R0[i][1]
        assert any(len(p)==1 for p in v)
        assert max(len(p) for p in v)<=2
        s=m//2;t=m-s
        assert R0[i][0]==2*(s*(s-1)+t*(t-1))
    fit([e[2]for e in g],R0)
print('PASS no 14 strict simultaneous detections')
