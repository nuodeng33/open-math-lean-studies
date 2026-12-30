"""Parity and rank test for actual Kummer tree twists. No check of geometric stability."""
from fractions import Fraction as F
from itertools import product, combinations
if not __debug__:raise RuntimeError('keep assertions enabled')
A=list(product(range(4),repeat=2))
chi={a:(-1)**a[0] for a in A}
xi={a:(-1)**(a[0]//2+a[1].bit_count()) for a in A}
eps={a: (1 if a in ((0,1),(0,2),(1,0)) else -1) if (not a[0])!=(not a[1]) else 0 for a in A}
def dot(a,b):return sum(a[k]*b[k]for k in A)
def check(n):
    assert n[1,0]>=1 and n[3,0]<=-1
    assert sum(n.values())==dot(n,chi)==0
    assert len({(n[a]-eps[a])%2 for a in A})==1
    return [F(n[a],2)for a in A]
assert dot(xi,eps)==0 and dot(xi,chi)==0
assert dot(eps,eps)==6 and dot(xi,xi)==16
D=[]
for b in (0,1,2160):
    x=check({a:eps[a]+b*xi[a]for a in A})
    assert sum(v*v for v in x)==F(3,2)+4*b*b
def rank(D):
   rows=[r[:]for r in D];pivot=0
   for j in range(16):
     for l in range(pivot,len(rows)):
        if not rows[l][j]:continue
        rows[l],rows[pivot]=rows[pivot],rows[l]
        p=rows[pivot];p=[x/p[j] for x in p]
        for i in range(pivot+1,len(rows)):
            rows[i]=[x-rows[i][j]*y for x,y in zip(rows[i],p)]
        pivot+=1;break
   return pivot
for a,c in combinations(A,2):
   if chi[a]!=chi[c]:continue
   D.append(check({x:5*eps[x]+2*(int(a==x)-int(c==x))for x in A}))
assert rank(D)==14
plus={(0,0),(1,2),(2,2)}
minus={(0,1),(0,3),(3,2)}
y={a:int(a in plus)-int(a in minus) for a in A}
assert sum(y.values())==dot(y,eps)==dot(y,chi)==dot(y,xi)==0
assert {(u,v)for u,v in A if (eps[u,v]+y[u,v])%2}=={(u,v)for u,v in A if not v%2}
assert {chi[a]for a in A if not y[a]}=={1,-1}
assert dot(y,y)==6 and xi[0,1]==xi[2,3]==-1 and eps[0,1]-eps[2,3]==1 and chi[0,1]==chi[2,3]==1
from math import gcd,lcm
def pair(t):
    x=1-2*(1+t)/(1+t*t)
    y=1-2*t*(1+t)/(1+t*t)
    assert x*x+y*y==2
    return x,y
a,b=pair(F(-13,12))
u=a*a-1;r=a*b
if u<0:u=-u
r=abs(r)
p0=-u/3
s=abs(p0.numerator)
# choose t=-1+c*s/d with d coprime to s, |t-(-1-sqrt(2))| small
d=2**12+1
while gcd(d,s)>1:d+=2
q0=-1+F(round(-(2**.5)*d/s)*s,d)
a0,b0=pair(q0)
u0=abs(b0)*r/4
N=lcm(p0.denominator,u0.denominator)
d=N;p=int(p0*N);q=int(u0*N)
print("sample", d,p,q)
assert gcd(p+q,p-q)==1 and d%2==p%2==0
print("PASS dual signs, independent torsion, orthogonal support, arithmetic example")
