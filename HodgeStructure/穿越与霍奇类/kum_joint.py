"""Exact six-point geometry on a Gaussian Kummer surface and the mixed columns."""
from itertools import combinations, product
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd
if not __debug__:raise RuntimeError('Assertions required')
def add(*V):return tuple(map(sum,zip(*V)))
def dot(U,V):return sum(x*y for x,y in zip(U,V))
def prod(s,V):return tuple(s*x for x in V)
def unit(i,n):return tuple(int(i==j)for j in range(n))
def tr(A):return list(zip(*A))
def mm(A,B):return tuple(tuple(dot(u,v)for v in tr(B))for u in A)
def neg(x,k):
    a,b=x%2,(x//2)%2
    c,d=(x//4)%2,x//8
    return (a*c+b*d)%2 if k else (a*d+b*c)%2
def mark(k,b,a):
    assert 0<=b<16 and 0<=a<16 and neg(a^b,k)
    return tuple(neg(x^b,k)-2*(x==a)for x in range(16))
def pairs(k):
    D={}
    for b,a in product(range(16),repeat=2):
        if neg(a^b,k):D[b,a]=mark(k,b,a)
    assert len(set(D.values()))==len(D)==96
    sols=defaultdict(list)
    for u,v in combinations(D,2):
        if dot(D[u],D[v])==2:sols[add(D[u],D[v])].append((u,v))
    assert len(sols)==2400 and all(len(s)==1 for s in sols.values())
    return {x:s[0]for x,s in sols.items()}
A=pairs(0); B=pairs(1); T=sorted(A.keys() & B.keys())
assert len(T)==288
for t in T:
    assert sum(t)==8 and dot(t,t)==16
    U,V=map(lambda x:mark(0,*x),A[t])
    W,X=map(lambda x:mark(1,*x),B[t])
    assert all(dot(h,k)==4 for h,k in product((U,V),(W,X)))
def inverse(A):
    n=len(A)
    M=[list(map(F,row+unit(i,n)))for i,row in enumerate(A)]
    for i in range(n):
        p=next(j for j in range(i,n)if M[j][i])
        M[p],M[i]=M[i],M[p]
        M[i]=prod(1/M[i][i],M[i])
        for j in range(n):
            if i!=j:M[j]=add(M[j],prod(-M[j][i],M[i]))
    assert all(tuple(row[:n])==unit(i,n) for i,row in enumerate(M))
    return tuple(tuple(row[n:])for row in M)
def mult(l):
    x=1
    for q in l:x=x*q.denominator//gcd(x,q.denominator)
    return x
def iinv(X):
    Z=inverse(X)
    r=mult([x for row in Z for x in row])
    Q=tuple(tuple(int(x*r)for x in row)for row in Z)
    assert mm(X,Q)==tuple(prod(r,unit(i,len(Z)))for i in range(len(X)))
    return r,Q
pick=[0,1,2,3,4,5,7,11,12,13,15,16,28,30,32,38]
H=[T[i]for i in pick]
data=[[m for c in A[t]+B[t] for m in c] for t in H]
Y=[(3,)+prod(-1,t) for t in H]+[(3,)+H[0]]
e,N=iinv(Y)
assert mm(N,Y)==mm(Y,N)
Y10=(-60,)+tuple(85-2*sum(t[i]for t in H+[H[0]])for i in range(16))
raw=[add(row,prod(2*s,Y10))for s,row in zip([1]*16+[-1],Y)]
rc,NN=iinv(raw)
assert mm(raw,NN)==mm(NN,raw)
print("17x17 inverse scalings",e,rc)
def coset(i,j):return (i^j) in {0,3,12,15}
def spec(t):return tuple(sorted(sum(t[s]for s in range(16)if coset(s,x))for x in (0,1,4,5)))
assert all(spec(t)==(0,0,4,4)for t in T)
S=[t for t in T if min(t)>=0]
assert len(S)==48
M=mm(tr(S),S)
assert all(M[i][j]==8*(1+int(coset(i,j))+4*int(i==j))for i,j in product(range(16),repeat=2))
# Coordinates y followed by 16 orthonormal exceptional axes Z
def prows(s,a,b,c,d):
    h=[sum(s[k+1]for k in range(16)if coset(k,j))for j in range(16)]
    m=F(sum(s[1:]),16)
    return (a*s[0],)+tuple(b*m+c*(F(q,4)-m)+d*(x-F(q,4))for x,q in zip(s[1:],h))
def weight(s,a,b,c,d):
    return prows(s,F(25,9)*a,F(25,4)*b,F(75,4)*c,F(75,2)*d)
def price(a,b,c,d):
    return F(25,9)*a*a+F(25,4)*b*b+F(225,4)*c*c+450*d*d
def direction(t,j):return prod(F(1,5),(3,)+prod(j,t))
D=[direction(t,j)for t,j in product(S,(-1,1))]
for a in [unit(i,4)for i in range(4)]+[(1,1,1,1),(2,-1,1,3)]:
    z=[weight(r,*a)for r in D]
    assert all(dot(u,u)==price(*a)for u in z)
    assert mm(tr(z),D)==tuple(prod(96,prows(unit(i,17),*a))for i in range(17))
assert price(1,1,1,1)==F(9275,18)
assert 22**2 < price(1,1,1,1)<23**2
print("Uniform cost squared 9275/18. 48 markers, 96 signed controls.")

# A concrete six-complex-dimensional torus test in rational quaternion rows.
def conj(q):return (q[0],-q[1],-q[2],-q[3])
def mul(q,r):
    a,b,c,d=q;e,f,g,h=r
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def form(row,j):
    y=unit(j,4)
    return tuple(t for p in row for q in row for t in mul(mul(conj(p),y),q))
def pivots(rows):
    M={};ind=[]
    for k,v in enumerate(rows):
        v=tuple(map(F,v))
        for i,b in sorted(M.items()):v=add(v,prod(-v[i],b))
        if not any(v):continue
        i=next(j for j,x in enumerate(v)if x)
        M[i]=prod(1/v[i],v);ind.append(k)
    return ind
def candidates():
    z=(0,0,0,0)
    for i in range(3):
        for j in range(i,3):
            for q in product((-1,0,1),repeat=4):
                if any(q):yield tuple(q if k==j else unit(0,4) if k==i else z for k in range(3))
A0=[(unit(0,4),(0,0,0,0),(0,0,0,0))]
gen=list(candidates())
for row in gen:
    if any(pivots([form(r,i) for i in (1,2,3)]+[form(row,3)])==[0,1,2]for r in A0):
        continue
    V=[form(A0[0],j)for j in (1,2)]+[form(r,3)for r in A0+[row]]
    if len(pivots(V))==len(V):A0.append(row)
    if len(A0)==17:break

assert len(A0)==17
for scale in range(1,30):
    rows=[tuple(prod(scale,x)for x in A0[0])]+A0[1:]
    V=[add(*(form(row,j)for row in rows))for j in (1,2)]+[form(row,3)for row in rows]
    if len(pivots(V))==19:break
assert len(pivots(V))==19
print("17 distinct quaternionic kernels, 19 independent negative forms, leading scale",scale)
