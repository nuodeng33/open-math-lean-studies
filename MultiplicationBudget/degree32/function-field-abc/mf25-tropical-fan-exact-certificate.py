from pickle import load
from itertools import combinations,islice
from math import factorial
from functools import reduce
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix
from mf25_Newton_tau_containment import full,normals
def det3(A):
 return (A[:,0,0]*(A[:,1,1]*A[:,2,2]-A[:,1,2]*A[:,2,1])
 -A[:,0,1]*(A[:,1,0]*A[:,2,2]-A[:,1,2]*A[:,2,0])
 +A[:,0,2]*(A[:,1,0]*A[:,2,1]-A[:,1,1]*A[:,2,0]))
def det4(A):
 return sum(((-1)**i*A[:,0,i]*det3(np.delete(A[:,1:,:],i,axis=2))for i in range(4)))
def cert(ns,P,V):
 A=np.asarray([x for x,y in ns],dtype=np.int64); c=np.asarray([y for x,y in ns],dtype=np.int64)
 An=max(1,int(np.abs(A).max()));cn=max(1,int(np.abs(c).max()))
 assert 4*factorial(4)*An**4*max(cn,1)<2**62 and int(np.abs(P).max())<2**31
 B=[np.asarray(U,dtype=np.int64)for U in V]
 for n,d in ns:assert sum(int(max(T@np.asarray(n,dtype=np.int64)))for T in B)==d
 # Sparse linear identities for both signs of all four basis vectors.
 for k,s in [(k,s)for k in range(4)for s in (-1,1)]:
  e=[s if j==k else 0 for j in range(4)]
  q=linprog(np.zeros(len(A)),A_eq=A.T,b_eq=e,bounds=(0,None),method='highs')
  assert q.success
  J=np.nonzero(q.x>1e-8)[0]
  U=Matrix(A[J].T.tolist());w=U.gauss_jordan_solve(Matrix(e))[0]
  assert U*w==Matrix(e) and all(t>=0 for t in w)
 print('exact supporting facets and boundedness',len(ns),flush=True)
 candidates=combinations(range(len(A)),4);Vout=set();done=0
 while ids:=list(islice(candidates,3000)):
  M=A[ids];rhs=c[ids]
  d=det4(M)
  R=d!=0
  if not R.any():continue
  M,d,rhs=M[R],d[R],rhs[R]
  Z=[]
  for j in range(4):
   N=M.copy();N[:,:,j]=rhs
   Z.append(det4(N))
  W=np.stack(Z,axis=1)
  sg=np.sign(d);W*=sg[:,None];d*=sg
  S=np.all(W@A.T<=d[:,None]*c[None,:],axis=1)
  for w,m in zip(W[S],d[S]):
   assert not np.any(w%m), (w,m)
   Vout.add(tuple(map(int,w//m)))
  done+=len(ids)
 assert Vout==set(map(tuple,P))
 print('exact feasible vertices equal computed vertices',len(Vout),'4-facet bases',done,flush=True)
if __name__=='__main__':
 V=full()
 ns,P=normals(V['s0']);cert(ns,P,[V['s0']])
 from mf25_tropical_normal_fan import full_mid
 N,Q,_=load(open('/tmp/mf25-tropical-normal-fan.pkl','rb'))
 cert(N,np.asarray(Q,dtype=np.int64),list({**full_mid(),**V}.values()))
