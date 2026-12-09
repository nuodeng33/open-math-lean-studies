from itertools import combinations
from sympy import Matrix
from pickle import load,dump
C,D,E=load(open('/tmp/mf25-tropical-ratio32-final-intrinsic-leading.pkl','rb'))
def feas(C):
 A=Matrix([x[:3]for x in C]).T
 n=A.cols
 for k in range(1,min(n,3)+1):
  for p in combinations(range(n),k):
   M=A[:,list(p)]
   for j in combinations(range(3),k):
    N=M[list(j),:]
    if not N.det():continue
    x=N.inv()*Matrix([1]*k)
    if all(a>=0 for a in x)and all(a>=1 for a in M*x):return True
 return False
R=[row for row in D if feas(row[2])]
print('prior candidate cells',len(D),'all 3 pole-coordinate sign constraints leave',len(R),flush=True)
for i,n,w,L,nm,P,d,A in R:
 print(i,n,w,'D',d,'leading term counts',[len(x)for x in P],flush=True)
dump(R,open('/tmp/mf25-tropical-ratio32-final-positive3.pkl','wb'))
