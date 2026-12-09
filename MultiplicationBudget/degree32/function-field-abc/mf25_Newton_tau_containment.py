from pickle import load,dump
from scipy.spatial import ConvexHull
import numpy as np
from math import gcd
from itertools import combinations
from functools import reduce
def determinant(A):
 return (int(A[0][0])*(int(A[1][1])*int(A[2][2])-int(A[1][2])*int(A[2][1]))
 -int(A[0][1])*(int(A[1][0])*int(A[2][2])-int(A[1][2])*int(A[2][0]))
 +int(A[0][2])*(int(A[1][0])*int(A[2][1])-int(A[1][1])*int(A[2][0])))
def normals(P):
 P=np.asarray(P,dtype=np.int64)
 H=ConvexHull(P)
 fs=set()
 for s in H.simplices:
  a=P[s];A=a[1:]-a[0]
  n=[(-1)**k*determinant(np.delete(A,k,1))for k in range(4)]
  if not any(n):continue
  d=reduce(gcd,map(abs,n));n=np.asarray([v//d for v in n],dtype=np.int64)
  c=int(a[0]@n)
  if max(P@n)>c:n=-n;c=-c
  assert max(P@n)==c
  fs.add((tuple(map(int,n)),c))
 return sorted(fs),P[H.vertices]
def full():
 from flint import fmpq_mpoly_ctx
 _,H,_,_,s0,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
 _,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
 _,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
 K=fmpq_mpoly_ctx.get(('b','r','J','q'))
 rd=lambda D:K.from_dict({e[:3]+(e[4],):v for e,v in D.items()})
 W,D,P,Q,T=map(rd,(W,DD,S,N,s0));P=P//W;Q=Q//D
 return {n:[tuple(map(int,e))for e in F.to_dict()]for n,F in [('W',W),('P',P),('Q',Q),('s0',T)]}
if __name__=='__main__':
 V=full()
 fs,Vs=normals(V['s0'])
 R=[np.asarray(V[n],dtype=np.int64)for n in ('W','P','Q')]
 D=[]
 for a,c in fs:
  p=sum(int(max(X@np.asarray(a)))for X in R)
  if p>2*c:D.append((a,p-2*c))
 print('full Newton support counts',[len(X)for X in V.values()],'s0 facets and vertices',len(fs),len(Vs),flush=True)
 print('violating facets',D,flush=True)
