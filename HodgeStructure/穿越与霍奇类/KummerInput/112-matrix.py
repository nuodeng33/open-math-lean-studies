"""Check the occupancy derivative and centered contractions on every elementary four-form."""
from itertools import combinations
def sign(a,b):return (-1)**sum((b & ((1<<i)-1)).bit_count()for i in range(n)if a>>i&1)
def prod(a,b):
 c={}
 for i,x in a.items():
  for j,y in b.items():
    if not i&j: c[i|j]=c.get(i|j,0)+x*y*sign(i,j)
 return {k:t for k,t in c.items() if t}
def dot(a,b):return sum(x*b.get(k,0)for k,x in a.items())
def low(a,b):
 c={}
 for i,x in a.items():
  for j,y in b.items():
    if j&i==i: c[i^j]=c.get(i^j,0)+x*y*sign(i,i^j)
 return {k:t for k,t in c.items()if t}

from random import Random
rng=Random(719)
def skew(N):
 return {m:r for i,j in combinations(range(N),2) if (m:=(1<<i)|(1<<j)) and (r:=rng.randint(-2,2))}
def form(M):
 return {(1<<i)|(1<<j):M[i][j]for i in range(n)for j in range(i+1,n) if M[i][j]}
def mm(A,B):
 return [[sum(x*y for x,y in zip(r,s))for s in zip(*B)] for r in A]
def mt(A):return list(zip(*A))
def plus(A,B):return [[x+y for x,y in zip(r,s)]for r,s in zip(A,B)]
def mat(Q):
 R=[[0]*n for i in range(n)]
 for k,v in Q.items():
    i=(k&-k).bit_length()-1; j=k.bit_length()-1
    R[i][j]=v;R[j][i]=-v
 return R
def scaled(k,Q):return {u:k*v for u,v in Q.items()if k*v}
def sm(*Q):return {k:r for k in set().union(*Q) if(r:=sum(t.get(k,0)for t in Q))}
def sandwich(B,D):
 return form(mm(mm(mat(B),mat(D)),mat(B)))
for n in (4,6,8):
 for t in range(8):
    B=skew(n); D=skew(n)
    square=sm(low(D,prod(B,B)), scaled(-2*dot(B,D),B))
    assert square==scaled(2,sandwich(B,D))
    m=mm(mat(B),mat(D))
    for J in combinations(range(n),4):
       W={sum(1<<i for i in J):1}
       H=low(D,low(D,prod(B,W)))
       L=low(D,W)
       HH=sm(H,scaled(-2*dot(D,B),L),scaled(-dot(D,L),B))
       deriv=form(plus(mm(m,mat(L)),mm(mat(L),mt(m))))
       assert HH==scaled(2,sm(deriv,low(sandwich(D,B),W)))
print('PASS all degree-four masks at 24 independent skew-matrix pairs')
