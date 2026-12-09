from pickle import load
from itertools import combinations,product
from sympy import Matrix
from scipy.optimize import linprog
Z,P,_=load(open('/tmp/mf25-tropical-ratio32-moving-W-fan.pkl','rb'));A=Matrix(list(Z));c=Matrix(list(Z.values()))
D=load(open('/tmp/mf25-tropical-ratio32-moving-W-envelope.pkl','rb'))
for w,f in Z.items():
 assert sum(max(d*w[0]+b*w[1]+q*w[2]for (a,b,q),(d,v)in E.items())for E in D.values())==f
for i,k in product(range(3),(-1,1)):
 e=Matrix([k if j==i else 0 for j in range(3)])
 t=linprog([0]*A.rows,A_eq=A.T.tolist(),b_eq=list(e),bounds=(0,None),method='highs')
 assert t.success
 js=[j for j,v in enumerate(t.x)if v>1e-8]
 B=A[js,:].T;s=B.gauss_jordan_solve(e)[0]
 assert B*s==e and all(v>=0 for v in s)
N=set()
for J in combinations(range(A.rows),3):
 U=A[list(J),:]
 if U.det()==0:continue
 v=U.inv()*c[list(J),:]
 if all(x<=0 for x in A*v-c):
  assert all(t.is_Integer for t in v);N.add(tuple(map(int,v)))
assert N==set(map(tuple,P))
print('exact supporting facets and boundedness',len(Z),'exact all vertices',len(N),flush=True)
from itertools import combinations
for path,axes in [('ratio32-shift',(0,)),('ratio32-A-shift',(0,2)),('ratio32-final-shift',(0,2))]:
 P=load(open('/tmp/mf25-tropical-'+path+'.pkl','rb'))
 for j in range(1,len(axes)+1):
  for I in combinations(axes,j):
   assert all(any(all(e[i]==0 for i in I)for e in D)for D in P.values())
 print(path,'exact zero-shift specialization supports nonzero',flush=True)
