from pickle import load
from pathlib import Path
from scipy.optimize import linear_sum_assignment
A,B,_=load(open('/tmp/mf25-p1-proj-results.pkl','rb'))
m,n=[max(i for i,j in Z) for Z in [A,B]]
def degby(Z,d):return [max([j for i,j in Z if i==k]+[-10**6]) for k in range(d+1)]
a,b=degby(A,m),degby(B,n)
w=[[-10**6]*(m+n) for _ in range(m+n)]
for i in range(n):w[i][i:i+m+1]=a
for i in range(m):w[n+i][i:i+n+1]=b
ii,jj=linear_sum_assignment(w,maximize=True)
h=[0]*(m+n)
for _ in range(m+n):
 old=h[:]
 for i,k in zip(ii,jj):
  for j,d in enumerate(w[i]):
   h[j]=max(h[j],h[k]+d-w[i][k])
 if h==old:break
u=[int(w[i][k]-h[k]) for i,k in zip(ii,jj)]
h=list(map(int,h))
assert all(w[i][j]<=u[i]+h[j] for i in range(m+n) for j in range(m+n))
upper=sum(u)+sum(h)
f=[int(c) for c in Path('/tmp/mf25-resultant-65537.txt').read_text().split()]
lower=max(i for i,c in enumerate(f) if c)
assert upper==lower==6335
print('rows =',u)
print('cols =',h)
print('leading coefficient modulo 65537:',f[lower])
print('PASS exact characteristic-zero degree =',upper)
