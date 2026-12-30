"""Exact incidences on the 896 rank-two markings. Python 3.11+, standard library."""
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

T=[(v,k,c)for v in V for k in (0,1) for c in F]
assert len(T)==896
for w in T:assert predicted(*w,*w)==tr0(*w,*w)==22
for v,w in combinations(T,2):
    assert predicted(*v,*w)==tr0(*v,*w)
print("PASS 896 diagonal values and 400960 unordered pair incidences")

def good(i,j):return not b(i,j)
pairs=[(i,j)for i,j in combinations(V,2)if good(i,j)]
def allgood(Q):return all(good(i,j) for i,j in combinations(Q,2))
triples=[Q for Q in combinations(V,3) if allgood(Q)]
quads=[Q for Q in combinations(V,4) if allgood(Q)]
assert len(pairs)==210 and len(triples)==420 and len(quads)==105
for i,j,k in triples:
    l=i^j^k
    assert l in V and allgood((i,j,k,l))
    assert L[i,j]==L[k,l] and L[i,k]==L[j,l] and L[i,l]==L[j,k]
    a,c,d=L[i,j],L[i,k],L[i,l]
    assert len(a&c&d)==2 and len(a|c|d)==8
    assert len(Z[i,j]&Z[i,k])==2
    assert not Z[i,j]&Z[i,k]&Z[i,l]
for i,j,k,l in quads:
    for h in (i,j,k,l):
        s=[Z[h,z]for z in (i,j,k,l)if z!=h]
        assert all(len(x&y)==2 for x,y in combinations(s,2))
        assert not s[0]&s[1]&s[2]
print("PASS 210 label pairs, 420 triples, 105 tetrads and their affine planes")

# For two doubled labels, the two residues always allow at least one third label.
cnt=Counter()
for i,j in pairs:
    opts=[k for k in V if k not in (i,j) and good(i,k) and good(j,k)]
    assert len(opts)==6
    for p in Z[i,j]:
        for q in Z[j,i]:
            n=sum(p in Z[i,k] and q in Z[j,k] for k in opts)
            cnt[n]+=1
assert cnt=={1:2520,3:840}
for i in V:
    for p in F:
        if st[i]>>p&1:continue
        assert sum(p in z for (v,j),z in Z.items() if v==i)==6
print("PASS two doubled labels admit either one or three extensions",dict(cnt))

M=[(12,0,0),(12,1,0),(13,0,0),(13,1,0),(18,0,0),(18,1,3)]
assert all(tr0(*v,*w)==10 for v,w in combinations(M,2))
def delta(v):
    return sum(tr0(*v,*w)-10 for w in M)
assert all(delta(v)==12 for v in M)
assert all(delta(v)<=0 for v in T if v not in M)
assert len(triples)*16*4*2*2**3==430080
assert len(quads)*8*2**8==215040
print("PASS six-fold witness, 430080 maximal sixes and 215040 maximal fours")
