"""Exact D4 supports and paths. No floating-point geometry or external packages."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import reduce
from itertools import combinations,product
from math import gcd
if not __debug__: raise RuntimeError("Please keep assertions enabled")

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def length(x):return dot(x,x)
def normal(u):
    v=tuple(u); d=gcd(*v)
    if not d:return None
    if next(a for a in v if a)<0:d=-d
    return tuple(a//d for a in v)
def roots(s):
    return sorted({normal(v) for v in product(range(-2,3),repeat=4) if length(v)==s})
def wedge(x,y):
    return normal(x[i]*y[j]-x[j]*y[i]for i,j in [(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)])
def determinant(B):
    if not B:return 1
    return sum((-1)**j*u*determinant([r[:j]+r[j+1:]for r in B[1:]])for j,u in enumerate(B[0]) if u)
def gram(W):return [[dot(x,y) for y in W]for x in W]
def vol(W):return determinant(gram(W))
def mat(f):return [[f(i,j)for j in range(4)]for i in range(4)]
def col(A):return list(zip(*A))
def mm(A,B):return [[dot(x,y)for y in col(B)]for x in A]
def cofact(Q,i,j):
    return (-1)**(i+j)*determinant([row[:i]+row[i+1:]for k,row in enumerate(Q)if k!=j])
def projector(W):
    if not W:return mat(lambda i,j:0)
    L=gram(W)
    inv=[[F(cofact(L,i,j),determinant(L))for j in range(len(L))]for i in range(len(L))]
    return mm(mm(col(W),inv),W)

L=roots(2);R=roots(4)
U=next(list(v) for v in combinations(L,4) if abs(determinant(list(v)))==2)
plane={}
for l,m in combinations(L,2):
    p=wedge(l,m)
    if length(p)==3 or length(p)==(p[0]+p[1])**2:
        plane.setdefault(p,[l,m])
planes=[v for p,v in sorted(plane.items())]
triples=[next(list(v)for v in combinations([l for l in L if not dot(l,r)],3)
              if vol(list(v))==4)for r in R]
basis=[[]]+[[l]for l in L]+planes+triples+[U]
n=len(basis);assert n==48
k=list(map(len,basis));Z=range(n)
assert Counter(k)=={0:1,1:12,2:22,3:12,4:1}
def primitive(W,j):
    return gcd(*(determinant(list(v)+list(b))for v in combinations(W,j)
                for b in combinations(U,4-j)))==2
assert all(primitive(w,len(w))for w in basis)
P=[projector(w)for w in basis]
def subset(i,j):
    return all(w==tuple(dot(v,w)for v in P[j])for w in basis[i])
def neigh(i,j):
    return k[i]+1==k[j] and subset(i,j)
A=[[[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]],
   [[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]],
   [[0,0,0,1],[0,0,-1,0],[0,-1,0,0],[1,0,0,0]]]
def ip(Q,B):return sum(dot(x,y)for x,y in zip(Q,B))
tr=[[ip(q,a)for a in A]for q in P]

height=[int(sum(row)) for row in tr]
twice=(0,n-1)
w=[F(vol(b)**2,2**(k[i]+1))*(2 if i in twice else 1)for i,b in enumerate(basis)]
assert sum(w)==56
half=[(i,j) for i,j in product(Z,repeat=2) if neigh(i,j)]
assert len(half)==144
edges=sorted((i,j)if height[i]<height[j]else(j,i) for i,j in half)
assert all(height[i]+1==height[j] for i,j in edges)
def tone(i):return next(j for j in range(3)if tr[i][j])
# The two-dimensional multiplicity spaces occur only at 0 and 47.
copies=[(0,48) if i==0 else (47,49) if i==47 else (i,) for i in Z]
arrow=[[0]*50 for _ in range(50)]
marked=2512635511192358357310381968047175507247104
v=((1,0),(0,1),(-1,-1))
for pos,(i,j) in enumerate(edges):
    s=(-1)**((marked>>pos)&1)
    if j in twice:
        for a,c in zip(copies[j],v[tone(i)]):arrow[i][a]=s*c
    elif i in twice:
        a,b=v[tone(j)]
        for u,c in zip(copies[i],(b,-a)):arrow[u][j]=s*c
    else:arrow[i][j]=s
assert all(not any(row)for row in mm(arrow,arrow))
def through(i,j):return [z for z in Z if (i,z)in edges and (z,j)in edges]
count=Counter()
for i,j in product(Z,repeat=2):
    route=through(i,j)
    if not route:continue
    count[k[i],k[j],len(route)]+=1
    if k[i]==k[j]:
        K=basis[i]+basis[j]
        assert primitive(K,k[i]+1)
        assert all(vol(list(V))==0 for V in combinations(K,k[i]+2))

print("D4 signed paths:",len(edges),"arrows,",sum(count.values()),"pairs,",sum(x*v for (*_,x),v in count.items()),"routes")
def edge_flux(i,j,r):
    a,b=tr[i][r],tr[j][r]
    if k[i]==0:return b
    if k[i]==1:return 2*a if w[j]==2 else F(3,4)*(F(3,2)*b-2*a)
    if k[i]==2:return -2*b if w[i]==2 else -F(3,4)*(F(3,2)*a-2*b)
    return -a
def sub(A,B):return mat(lambda i,j:A[i][j]-B[i][j])
def smul(x,A):return mat(lambda i,j:x*A[i][j])
def combine(q):
    return mat(lambda i,j:sum(Q[i][j] for Q in q))
for r,H in enumerate(A):
    for t in Z:
        E=P[t];F0=sub(P[47],E)
        for d,S in [(1,E),(0,F0)]:
            terms=[smul(edge_flux(i,j,r),sub(P[j],P[i]))for (i,j)in half if (i,j)[d]==t]
            assert combine(terms)==smul(w[t],mm(mm(S,H),S))
flow0={(i,j):sum(edge_flux(i,j,r)for r in range(3))for i,j in half}
flux={e:flow0[e] if e in flow0 else -flow0[e[::-1]] for e in edges}
assert min(flux.values())>0
for t in Z:
    net=sum(x*((i==t)-(j==t)) for (i,j),x in flux.items())
    assert net==-2*w[t]*sum(tr[t])
print("All three identities and 144 positive fluxes verified.")

# Apart from 0 and 47 the graph is connected, as are the lines joined
# via planes. Each such pair of line labels extends independently.
seen={1}
for _ in range(12):
    for j in range(13,35):
        lines={i for i in range(1,13) if (i,j)in half}
        if seen.intersection(lines):seen.update(lines)
        for i,h in combinations(lines,2):
            assert primitive(basis[i]+basis[h],2)
assert seen==set(range(1,13))
assert all(any((i,j)in half for i in Z)for j in Z if j)
assert all(any((i,j)in half for j in Z)for i in Z if i!=47)
for k0 in twice:
    for q in [0,1]:
        ns=[e[1-q]for e in edges if e[q]==k0]
        assert Counter(map(tone,ns))=={i:2 for i in range(3)}
        assert all(flux[e]==1 for e in edges if e[q]==k0)
print("Line-plane connectedness, primitive extensions and colors verified.")

# Forms are indexed by subsets of the 16 real coordinates.
def times(A,B):
    r=defaultdict(int)
    for m,c in A.items():
        for h,d in B.items():
            if not m&h:
                x=m; e=0
                while x:
                    i=x&-x
                    e+=(h&(i-1)).bit_count()
                    x-=i
                r[m|h]+=c*d*(-1)**e
    return {v:c for v,c in r.items() if c}
def add(*terms):
    r=defaultdict(int)
    for a,m in terms:
        for k0,b in m.items():r[k0]+=a*b
    return {k0:c for k0,c in r.items() if c}
def wedge2(i,j):
    assert i!=j
    return {2**i+2**j:1 if i<j else -1}
def checked(a):
    x=int(a);assert x==a
    return x
def form(M):
    return add(*[(checked(M[i][j])*(-1)**(q//2),wedge2(4*i+q,4*j+q+1))
        for i,j,q in product(range(4),range(4),(0,2))if M[i][j]])
def summed(a,b,c,d,t):
    return add(*[(s,wedge2(4*i+r,4*i+z))for i in range(4)
                 for r,z,s in [(a,b,1),(c,d,t)]])
AX=[summed(*v)for v in [(0,1,2,3,1),(0,2,1,3,-1),(0,3,1,2,1),
                        (0,2,1,3,1),(0,3,1,2,-1)]]+[form(b)for b in A]

def weighted():
    r=[defaultdict(int) for _ in range(9)]
    for i,t in enumerate(P):
        x=form(smul(6,sub(smul(2,t),P[47])))
        h={0:checked(8*w[i])}
        for j in range(9):
            for u,vv in h.items():r[j][u]+=vv
            h=times(x,h)
    from math import factorial
    return [{k0:checked(F(v,8*6**j*factorial(j))) for k0,v in z.items() if v}
            for j,z in enumerate(r)]
def lower(X,v):
    a=defaultdict(int)
    for u,s in X.items():
        for h,d in v.items():
            if h&u==u:
                y=h-u
                a[y]+=s*d*times({u:1},{y:1})[h]
    return {u:c for u,c in a.items()if c}
def star(u):
    return {(65535-k0):v*times({k0:1},{65535-k0:1})[65535] for k0,v in u.items()}
Q=weighted()
assert Q[0]=={0:56} and all(not Q[j]for j in (1,3,5,7))
Ztotal=add(*[(1,t)for t in Q])
assert star(Ztotal)==Ztotal
eps=[1]*3+[-1]*5
twiceOmega=add(*[(s,times(x,x))for x,s in zip(AX,eps)])
assert not add((1,Q[2]),(2,twiceOmega))
extra=add((24,Q[4]),(-1,times(twiceOmega,twiceOmega)))
assert len(extra)==128
for x,s in zip(AX,eps):
    assert not add((1,lower(x,Ztotal)),(s,times(x,Ztotal)))
    assert not times(x,extra) and not lower(x,extra)
print("Normalized mass 56, second character -Omega/14, 128 middle corrections, 8 equations.")
