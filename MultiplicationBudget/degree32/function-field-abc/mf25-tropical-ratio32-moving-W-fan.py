from pickle import load,dump
from itertools import combinations
from math import gcd
from functools import reduce
import numpy as np
from scipy.spatial import ConvexHull
D=load(open('/tmp/mf25-tropical-ratio32-moving-W-envelope.pkl','rb'))
R={k:np.array(sorted({(d,b,q)for(a,b,q),(d,v)in V.items()}),dtype=np.int64)for k,V in D.items()}
P=np.zeros((1,3),dtype=np.int64)
for k,T in R.items():
 U=np.unique((P[:,None,:]+T[None,:,:]).reshape(-1,3),axis=0)
 if np.linalg.matrix_rank(U-U[0])==3:U=U[ConvexHull(U).vertices]
 P=U
H=ConvexHull(P);P=np.array(sorted(map(tuple,P[H.vertices])))
H=ConvexHull(P);F={}
for s in H.simplices:
 p=P[s];w=np.cross(p[1]-p[0],p[2]-p[0]);g=reduce(gcd,map(abs,map(int,w)))
 if not g:continue
 w=w//g;v=int(p[0]@w)
 if (P@w).max()>v:w=-w;v=-v
 assert (P@w).max()==v
 assert sum(int((X@w).max())for X in R.values())==v
 F[tuple(map(int,w))]=frozenset(np.nonzero(P@w==v)[0])
N=list(F);fac=list(F.values())
I=set(fac)
for a,b in combinations(fac,2):
 if a&b:I.add(a&b)
# all vertices as well
I.update(frozenset([i])for i in range(len(P)))
L=[]
for S in I:
 w=[n for n,F in zip(N,fac)if S<=F]
 if not any(a>0 for a,b,c in w):continue
 q=np.array(w).sum(axis=0)
 V={}
 for n,U in R.items():
  m=(U@q).max();V[n]=[tuple(map(int,e))for e in U if e@q==m]
 if not all(len(V[n])>=2 for n in ('19','18','15')):continue
 deltas=[sum(int((R[k]@t).max())for k in ('W','P','Q'))-2*int((R['s0']@t).max())for t in map(np.asarray,w)]
 if not any(v>0 for v in deltas)and len(V['s0'])==1:continue
 L.append((w,V,deltas))
print('exact supporting facets',len(F),'vertices',len(P),'candidate cells',len(L),flush=True)
dump((dict(zip(N,[int((P@np.asarray(w)).max())for w in N])),P.tolist(),L),open('/tmp/mf25-tropical-ratio32-moving-W-fan.pkl','wb'))
