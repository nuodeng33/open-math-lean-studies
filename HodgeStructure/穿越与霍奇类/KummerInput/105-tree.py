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
for depth in [1,2,3,4,5,6]:
 for p in range(depth+1):
    k=2*p
    for a in range(k+1):
      m=2*a-k-1
      assert m%2==1
for size in range(1,32):
   # internal links carry +1, external incoming edges adjust by +/- 1.
   for k in [2*(size-1),2*size,4*size]:
      ext=k-size+1
      for a in range(ext+1):
         for s in (-1,1):
           m=s-k+2*a+(size-1)
           assert (m-size)%2==0
           if m==0:
              assert size>=2 and size*eps[1,0]>=2 and size*eps[3,0]<=-2
print('PASS: 14-dimensional admissible span, six signs, parity and zero-degree case')
