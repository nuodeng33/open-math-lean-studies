from mf25_Newton_tau_containment import normals,full
import numpy as np
from scipy.spatial import ConvexHull
from pickle import load,dump
from itertools import combinations,product
from math import gcd
from functools import reduce
def vertices(P):
 P=np.asarray(P,dtype=np.int64)
 r=np.linalg.matrix_rank(P-P[0])
 if r==0:return P[:1]
 if r==1:
  i=next(i for i in range(P.shape[1])if P[:,i].min()!=P[:,i].max())
  return P[[P[:,i].argmin(),P[:,i].argmax()]]
 I=next(I for I in combinations(range(P.shape[1]),r) if np.linalg.matrix_rank(P[:,I]-P[0,list(I)])==r)
 return P[ConvexHull(P[:,I]).vertices]
def full_mid():
 _,_,rows,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
 return {str(k):sorted({tuple(map(int,(e[0],e[1],e[2],e[4])))for e in rows[k]})for k in (19,18,15)}
def pos2(N):
 for a,b,*_ in N:
  if a>0 and b>0:return True
 for (a,c,*_),(b,d,*_) in product(N,repeat=2):
  if a>0 and d>0 and a*d>b*c:return True
 return False
if __name__=='__main__':
 V={k:list(D)for k,D in load(open('/tmp/mf25-tropical-ratio32-final-shift.pkl','rb')).items()}
 R={k:np.asarray(P,dtype=np.int64)for k,P in V.items()}
 P=np.zeros((1,4),dtype=np.int64)
 for k,T in R.items():
  U=vertices(np.unique(T,axis=0))
  P=vertices(np.unique((P[:,None,:]+U[None,:,:]).reshape(-1,4),axis=0))
  print('Minkowski term',k,'input vertices',len(U),'partial sum vertices',len(P),flush=True)
 P=np.array(sorted(set(map(tuple,P))))
 ns,C=normals(P)
 F=[]
 for n,c in ns:F.append(frozenset(np.nonzero(P@np.array(n)==c)[0]))
 Faces=set(F); fresh=Faces.copy()
 while fresh:
  cand={a&b for a in fresh for b in F if a&b}
  fresh=cand-Faces
  Faces|=fresh
 print('common fan facets',len(F),'proper faces',len(Faces),flush=True)
 Q=[]
 for I in Faces:
  ns0=[n for J,(n,c) in zip(F,ns) if I<=J]
  if not pos2(ns0):continue
  q=np.asarray(ns0,dtype=np.int64).sum(axis=0)
  A={}
  for k,T in R.items():
   x=T@q; mask=x==max(x);A[k]=[tuple(map(int,e))for e in T[mask]]
  if not all(len(A[k])>=2 for k in ('19','18','15')):continue
  vals=[sum(max(int(e@np.array(n))for e in P) for P in [R[k]for k in ('W','P','Q')])-2*max(int(e@np.array(n))for e in R['s0'])for n in ns0]
  may=any(x>0 for x in vals) or len(A['s0'])>=2
  row=(len(I),ns0,A,vals,may)
  Q.append(row)
 from collections import Counter
 print('br positive necessary high cells',len(Q),'by ray dimension',Counter(len(x[1])for x in Q),flush=True)
 print('potential tau cells',sum(x[-1]for x in Q),'by ray count',Counter(len(x[1])for x in Q if x[-1]),flush=True)
 dump((ns,P.tolist(),Q),open('/tmp/mf25-tropical-ratio32-final-normal-fan.pkl','wb'))
