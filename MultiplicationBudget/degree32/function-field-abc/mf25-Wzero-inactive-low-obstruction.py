"""Homogeneous low obstruction in the bounded zero-feedback W-zero chart."""
from pathlib import Path
from pickle import load,dump
from itertools import combinations
s=Path(__file__).with_name('mf25-Wzero-z-field-freeze.py').read_text()
exec(s[:s.index('free=argv')])
ns,L,_,R=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
one=Q(1)
z=fmpq_poly([0,1]);r=Q((1-z*z)/3)
b=Q(fmpq_poly([-2,4,-26,10,-11,1]),18*fmpq_poly([4,-1,1]))
def values(D,vals,ex=()):
 ans={}
 for I,c in D.items():
  v=dict(zip(ns,I))
  if any(v.get(y,0) for y in ('A','U','nu','J0')):continue
  u=Q(c)
  for y,a in vals.items():
   for _ in range(v[y]):u=u*a
  k=tuple(v[y] for y in ex)
  ans[k]=ans.get(k,Q())+u
 return {k:x for k,x in ans.items() if x}
def det(A):
 A=[x[:] for x in A];d=Q(1)
 for j in range(len(A)):
  k=next((i for i in range(j,len(A)) if A[i][j]),None)
  if k is None:return Q()
  if j!=k:A[j],A[k]=A[k],A[j];d=-d
  u=A[j][j];d=d*u
  for i in range(j+1,len(A)):
   v=A[i][j]/u
   if v:A[i]=[x-v*y for x,y in zip(A[i],A[j])]
 return d
l=values(L[5],dict(b=b,r=r),('h','k'))
n=values(L[9],dict(b=b,r=r),('h','k'))
P=(l.get((0,1),Q()),-l.get((1,0),Q()))
Q1=(n.get((0,1),Q()),-n.get((1,0),Q()))
assert not (n.get((1,0),Q())*P[0]+n.get((0,1),Q())*P[1])
print('fifth row pivot ranks',[(x.deg()) for x in P],flush=True)
B=['a','l','i','u','v','F']
U=[L[u] for u in (6,11,7,3,'prefix')]+[R]
def build(h,k):
 A=[]
 for d in U:
  C=values(d,dict(b=b,r=r,h=h,k=k),tuple(B))
  assert all(sum(i)==1 for i in C)
  A.append([C.get(tuple(int(k==i) for k in range(6)),Q()) for i in range(6)])
 return A
out={}
for tag,(h,k) in [('row5',P),('row9',Q1)]:
 D=det(build(h,k))
 print(tag,'low determinant',D.deg(),[(x.degree(),e,str(x) if x.degree()<8 else '') for x,e in D.n.factor()[1]] if D else 'identically zero',flush=True)
 out[tag]=D.data()
Z=build(Q(),Q())
N=None
for sel in combinations((1,2,3,4),3):
 D=det([Z[i][3:] for i in sel])
 if D:N=D.n if N is None else N.gcd(D.n)
print('zero odd amplitude exact z gcd',N.degree() if N else None,[(x.degree(),e,str(x) if x.degree()<8 else '') for x,e in N.factor()[1]] if N else [],flush=True)
dump((out,list(N) if N else None,[x.data() for x in (*P,*Q1)]),open('/tmp/mf25-Wzero-inactive-low-obstruction.pkl','wb'))
