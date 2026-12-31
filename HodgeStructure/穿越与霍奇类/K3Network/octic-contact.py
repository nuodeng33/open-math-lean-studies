from itertools import product
from math import comb

if not __debug__:
 raise SystemExit('Do not run with python -O')
def mons(n):
 return [(a,b,n-a-b) for a in range(n+1) for b in range(n-a+1)]
F=[1,0,-1,-1,-1,1,0,-1,1,1,0,-1,0,-1,0,-1,-1,-1,0,0,0,-1,-1,0,1,0,-1,0]
A=[-1,-1,1,1,0,-1,0,-1,-1,-1]
B=[1,1,-1,-1,-1,0,-1,1,1,1]
def row(f,j,w):
 r=[0]*45
 for a,x in zip(mons(6),f):
  for b,y in zip(mons(3),w):
   if x*y*a[j]:
    c=tuple(a[i]+b[i]-(i==j) for i in range(3))
    r[mons(8).index(c)]+=x*y*a[j]
 return r
def unit(n,j):return [int(i==j) for i in range(n)]
def direction(f):return [x+y for x,y in zip(row(f,0,A),row(f,1,B))]
mat=[direction(unit(28,i)) for i in range(28)]+[row(F,j,unit(10,i)) for j in range(2) for i in range(10)]
def pivots(a,p=1009):
 b=[r[:] for r in a];n=len(b);m=len(b[0]);piv=[];t=1
 for j in range(m):
  i=len(piv)
  k=next((k for k in range(i,n) if b[k][j]%p),None)
  if k is None:continue
  if i!=k:b[i],b[k]=b[k],b[i];t=-t
  t=t*b[i][j]%p
  inv=pow(b[i][j],-1,p)
  for k in range(i+1,n):
   c=b[k][j]*inv%p
   b[k]=[(x-c*y)%p for x,y in zip(b[k],b[i])]
  piv.append(j)
 return piv,t
fixed=mat[1:46]
piv,det=pivots(fixed)
assert len(piv)==45 and det==11
print("Rank certificate over F_1009. Rows 1 through 45, determinant",det)

def splits(d):
 minima={}
 for bits in product([0,1],repeat=7):
  e=[0]
  for bit in bits:e.append(e[-1]+bit)
  shift,r=divmod(d-28-sum(e),8)
  if r:continue
  e=tuple(x+shift for x in e)
  a=sum(max(x+1,0) for x in e)
  N=sum(x>=y+2 for x in e for y in e)
  if a not in minima or minima[a]>N:minima[a]=N
 return [minima[i] for i in range(max(minima)+1)]
N18=splits(18)
N19=splits(19)
assert N18==[0,3,8,11,15,17,19]
assert N19==[0,2,6,10,14,16,18]
print("Codimensions for degrees 18 and 19",N18,N19)
exceptional=[(a,b) for a in range(7) for b in range(7)
             if 2*a+b>=max(N18[a],N19[b])]
assert exceptional==[(0,0),(1,1)]
print("Boundary exceptions",exceptional)

def catalan(k):return comb(2*k,k)//(k+1)
def tableau(k,j):return comb(k,j)-(comb(k,j-1) if j else 0)
g=21
for k in range(g+1):
 assert sum(tableau(k,j)**2 for j in range(k//2+1))==catalan(k)
D=sum(comb(g,k)**2*4**(g-k)*catalan(k) for k in range(g+1))
assert D==36965130987390506012700 and D%8==4
print("Wronskian intersection count with multiplicity",D)
