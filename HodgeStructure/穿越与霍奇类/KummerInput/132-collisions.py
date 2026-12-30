"""Exact collisions of positive four-term equal-weight sums among 896 markings."""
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



keys=[(i,k,c)for i in sorted(V)for k in (0,1)for c in F]
id0={z:i for i,z in enumerate(keys)}
def vid(i,k,c):return id0[(i,k,c)]
R=[sum(1<<j for j,v in enumerate(keys)if tr0(*w,*v)==10)for w in keys]
def bits(x):
 while x:
    y=x&-x; x^=y
    yield y.bit_length()-1
def mutual(s):
 i,j,k,h=s
 return R[i]&R[j]&R[k]&R[h]
allstats=Counter()
def opp(X):
    y=mutual(X)
    if y.bit_count()<4:return 1
    assert y.bit_count()==12
    full=y|sum(1<<i for i in X)
    # The equal face is the orthogonal sum of four centered tetrahedra.
    left=full
    for _ in range(4):
        v=(left&-left).bit_length()-1
        part=full & ~R[v]
        assert part & ~left==0 and part.bit_count()==4
        for i in bits(part):
            assert full & ~R[i] == part
            assert all(i==j or tr0(*keys[i],*keys[j])==6 for j in bits(part))
        left^=part
    assert not left
    return 4
def two():
 stats=Counter()
 for v,w in combinations(V,2):
    if b(v,w):continue
    for k in [0,1]:
      for l in [0,1]:
        def bins(v,w,k):
            z=min(Z[v,w])if k else 0
            return [[vid(v,k,c^z)for c in C]for C in sorted(set(coset(L[v,w],i)for i in F),key=min)]
        a,b0=bins(v,w,k),bins(w,v,l)
        for i,B in enumerate(a):
          for j,D0 in enumerate(b0):
            if i==j:continue
            for s in combinations(B,2):
               for t in combinations(D0,2):
                 u=s+t; y=opp(u)
                 stats[y]+=1
 assert stats=={1:322560,4:40320}
 allstats['pairs']=stats[4]
def one():
    stats=Counter()
    for v in V:
      for k in (0,1):
        for q in combinations(range(16),4):
            stats[opp([vid(v,k,c)for c in q])]+=1
    assert stats=={1:98560,4:3360}
    allstats['pure']=stats[4]
def mixed():
 chain={}
 base=sum(1<<(6*j)for j in range(256))
 def lift(y):
    return sum(1<<(6*j)for j in bits(y))
 codes=[base-2*lift(H[i][c]) if k else 4*lift(P[i][c])for i,k,c in keys]
 for i in V:
   for p in (1,2,3):
    for s in combinations(F,p):
      c=[y for y in F if all(st[i]>>(x^y)&1 for x in s)]
      for t in combinations(c,4-p):
        q=sum(codes[vid(i,0,x)]for x in s)+sum(codes[vid(i,1,x)]for x in t)
        chain.setdefault(q,[]).append((i,p,s,t))
 out=Counter((len(v),tuple(sorted(set(p for i,p,s,t in v))))for v in chain.values())
 assert out=={(2,(1,3)):8960,(16,(2,)):210}
 allstats['two']=8960
 allstats['sixteen']=210
one();two();mixed()
from math import comb
N=896
total=N+N*(N-1)+comb(N,2)+N*comb(N-1,2)+comb(N,4)
cnt={2:allstats['two'],4:(allstats['pure']+allstats['pairs'])//4,16:allstats['sixteen']}
assert cnt=={2:8960,4:10920,16:210}
affected=sum(a*j for a,j in cnt.items())
paircount=sum(comb(a,2)*j for a,j in cnt.items())
print("PASS all repeated classes by multiplicity",cnt)
print("PASS total, distinct, repeated supports and pairs",total,total-affected+sum(cnt.values()),affected,paircount)
