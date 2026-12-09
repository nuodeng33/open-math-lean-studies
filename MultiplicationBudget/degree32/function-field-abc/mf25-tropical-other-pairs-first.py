from mf25_Newton_tau_containment import full
from pickle import load,dump
from collections import Counter
from itertools import combinations,product
import numpy as np
ns,verts,br=load(open('/tmp/mf25-tropical-normal-fan.pkl','rb'))
_,_,rows,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
U={str(k):sorted({tuple(map(int,(e[0],e[1],e[2],e[4])))for e in rows[k]})for k in (19,18,15)}
R={k:np.asarray(P,dtype=np.int64) for k,P in {**U,**full()}.items()}
P=np.array(verts,dtype=np.int64)
F=[frozenset(np.nonzero(P@np.array(n)==c)[0])for n,c in ns]
Faces=set(F);fresh=Faces.copy()
while fresh:
 cand={a&b for a in fresh for b in F if a&b}
 fresh=cand-Faces;Faces|=fresh
assert len(Faces)==904
def possible(N,i,j):
 A=[(n[i],n[j])for n in N]
 return any(a>0 and b>0 for a,b in A) or any(a>0 and d>0 and a*d>b*c for (a,c),(b,d)in product(A,repeat=2))
def forced(N,i):
 return all(n[i]>=0 for n in N)and any(n[i]>0 for n in N)
V=[];count=Counter()
for I in Faces:
 N=[n for J,(n,c)in zip(F,ns) if I<=J]
 if forced(N,0) and forced(N,1):continue
 pairs=[(i,j)for i,j in combinations(range(4),2) if (i,j)!=(0,1) and possible(N,i,j)]
 if not pairs:continue
 q=np.asarray(N,dtype=np.int64).sum(axis=0)
 A={}
 for k,T in R.items():
  x=T@q;A[k]=[tuple(map(int,e))for e in T[x==max(x)]]
 if not all(len(A[k])>=2 for k in ('19','18','15')):continue
 vals=[sum(max(int(e@np.array(n))for e in R[k])for k in ('W','P','Q'))-2*max(int(e@np.array(n))for e in R['s0'])for n in N]
 may=any(x>0 for x in vals) or len(A['s0'])>=2
 V.append((len(I),N,A,vals,may,pairs))
 for pair in pairs:count[pair,may]+=1
print('other-pair superset',len(V),'potential tau',sum(t[4] for t in V),'by pair',sorted(count.items()),flush=True)
dump((ns,verts,V),open('/tmp/mf25-tropical-other-pairs-first.pkl','wb'))
