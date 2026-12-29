"""Exact pure Spin(3,5) Chern table; independent integer checks in exterior algebra."""
from itertools import combinations
if not __debug__: raise RuntimeError('Do not run with -O.')
from collections import defaultdict
def clean(a):return {k:v for k,v in a.items() if v}
def ax(a,s,b):
    c=a.copy()
    for k,v in b.items():
        c[k]=c.get(k,0)+s*v
    return clean(c)
def mul(a,b):
    c=defaultdict(int)
    for k,v in a.items():
        for j,u in b.items():
            if k&j:continue
            kk=k;sg=0
            while kk:
                l=kk&-kk
                sg+=(j&(l-1)).bit_count()
                kk-=l
            c[k|j]+=(-1)**sg*v*u
    return clean(c)
def shift(a,d):return {i<<d:t for i,t in a.items()}
def prod(*args):
    x={0:1}
    for a in args:x=mul(x,a)
    return x
def sumof(*args):
    x={}
    for a in args:x=ax(x,1,a)
    return x
def scale(c,a):return {k:v*c for k,v in a.items() if v*c}
def degree(a,k):return {i:t for i,t in a.items() if i.bit_count()==k}
def ext(values):
    x,y,u,v=values
    xy,xu,xv,yu,yv,uv=[mul(a,b) for a,b in combinations(values,2)]
    p=prod(x,y,u,v);one={0:1}
    return [ax(one,-4,p),sumof(xy,uv),ax(xu,-1,yv),sumof(xv,yu),ax(xy,-1,uv),sumof(xu,yv),ax(xv,-1,yu),ax(one,4,p)]
def Q(a,b):
    return sumof(mul(a[0],b[1]),scale(-1,mul(a[1],b[0])),scale(-1,mul(a[2],b[3])),mul(a[3],b[2]))

u=[{1<<j:1}for j in range(16)]
x,y,z,w=[u[k:k+4]for k in [0,4,8,12]]
def build(p,q):
    U=ext(p);V=ext(q)
    I=[1,1,1,-1,-1,-1]
    a=prod(*p);b=prod(*q)
    C=sumof({0:1},scale(-6,sumof(a,b)),scale(16,mul(a,b)),*[scale(-s,mul(i,j)) for s,i,j in zip(I,U[1:7],V[1:7])])
    X=[sumof(mul(U[j],V[0]),mul(U[0],V[j])) for j in range(1,7)]
    X.append(scale(4,ax(a,-1,b)));X.append(ax(prod(*[sumof(i,j) for i,j in zip(p,q)]),-1,prod(*[ax(i,-1,j)for i,j in zip(p,q)])))
    return C,X
C,X=build(x,y);D,Y=build(z,w)
def p0(a,b):
    return sumof(mul(a[0],b[1]),scale(-1,mul(a[1],b[0])),mul(a[2],b[3]),scale(-1,mul(a[3],b[2])))
def lower(p,a):
    d=defaultdict(int)
    for m,u in a.items():
        for k,v in p.items():
            if m&k!=k:continue
            j=m^k;kk=k;sg=0
            while kk:
                l=kk&-kk;sg+=(j&(l-1)).bit_count();kk-=l
            d[j]+=u*v*(-1)**sg
    return clean(d)
PY=ax(p0(x,z),-1,p0(y,w))
def act(a,p=PY,s=1):
    return ax(scale(4,mul(p,a)),s,lower(p,a))
W=mul(C,D)
def corr(c7,c8):
    return sumof(*[scale(s,mul(p,q)) for s,p,q in zip([1,1,1,-1,-1,-1,c7,c8],X,Y)])

L0=ax(sumof(ext(x)[1],ext(w)[1]),-1,sumof(ext(y)[1],ext(z)[1]))
L1=sumof(p0(x,y),p0(z,w))
L2=ax(p0(x,z),-1,p0(y,w))

from functools import lru_cache
from itertools import product
from fractions import Fraction as QF
T=ax(W,-1,corr(1,-1))
def point(L):
    return prod(*[sumof(*[scale(a,v[i])for a,v in zip(L,[x,y,z,w])]) for i in range(4)])
def p2(u,v):return mul(point(u),point(v))

A=sumof(*[p2((1,0,k,0),(0,-k,0,1))for k in (1,-1)])
def reduce(a,e=1):return ax({0:1},-e,point(a))
def half(a):return tuple(QF(i,2) for i in a)
e=[tuple(1 if i==j else 0 for j in range(4))for i in range(4)]
def PF(*rows):
    return prod(*[reduce(i,8) for i in rows])
P1=PF(e[0],e[3],half([1,-1,-1,1]),half([1,-1,1,-1]))
P2=PF(e[1],e[2],half([1,1,1,1]),half([1,1,-1,-1]))
Hs=[(1,-1,1,1),(1,-1,-1,-1),(1,1,-1,1),(1,1,1,-1)]
Q1=sumof(*[mul(point(h),PF(e[0],e[2]))for h in Hs[:2]])
Q2=sumof(*[mul(point(h),PF(e[1],e[3]))for h in Hs[2:]])
M9=ax(scale(QF(1,2),sumof(P1,P2)),QF(-1,4),sumof(Q1,Q2))

assert T==M9
def H(i):return point(half(Hs[i]))
assert scale(2,A)==scale(32,sumof(mul(H(0),H(3)),mul(H(1),H(2))))
pure=ax(T,2,A)
assert all(not act(pure,L)for L in (L0,L1,L2))
G,Q1=build(z,x); J,Q2=build(w,y)
Raw=mul(G,J)
for i,(p,q) in enumerate(zip(Q1,Q2)):
    Raw=ax(Raw,(-1 if i in (0,1,2,6,7) else 1),mul(p,q))
charts=sumof(*[p2((0,0,1,k),(1,k,0,0))for k in (-1,1)])
assert pure==ax(Raw,2,charts)
assert all(v.denominator==1 for v in pure.values())
assert pure[0]==1 and pure[65535]==256
print('PASS: both expressions and four supports, three infinitesimal equations,',len(pure),'terms')
