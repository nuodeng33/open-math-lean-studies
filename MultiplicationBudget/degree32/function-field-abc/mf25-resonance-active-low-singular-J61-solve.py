"""Reconstruct the J-loss low solutions using constant pivots over Q[r]/F61."""
from itertools import permutations
from flint import fmpq_poly,ctx
from pickle import load,dump
ctx.threads=1
rr,bb,Odd,N,M=load(open('/tmp/mf25-resonance-active-low-singular-J61-low.pkl','rb'))
f=fmpq_poly(rr)
one=fmpq_poly([1]);zero=fmpq_poly()
def to(x):return fmpq_poly(x)
def inv(x):
 a,b,_=x.xgcd(f);assert a.degree()==0
 return (b/a[0])%f
def add(D,E):
 y=D.copy()
 for k,a in E.items():
  b=(y.get(k,zero)+a)%f
  if b:y[k]=b
  else:y.pop(k,None)
 return y
def scale(D,a):return {k:b for k,v in D.items() if (b:=(a*v)%f)}
def neg(D):return scale(D,-one)
def mul(D,E):
 y={}
 for (i,j),a in D.items():
  for (k,l),b in E.items():
   v=y.get((i+k,j+l),zero)+a*b
   y[i+k,j+l]=v%f
 return {k:a for k,a in y.items() if a}
C=lambda a:{(0,0):a} if a else {}
a=to(N['a'][(0,0,0,0,0)]);d=to(N['a'][(0,1,0,0,0)])
s=(-a*inv(d))%f
assert s
def ev(X):
 Y={}
 for (j,i,q,t,T),c in X.items():
  assert not q and not t and not T
  Y=add(Y,{(j,0):to(c)*s**i})
 return Y
for x in N.values():assert not ev(x)
X=[[ev(x) for x in row] for row in M]
def det(Mat):
 n=len(Mat);ans={}
 for p in permutations(range(n)):
  z=C(one)
  for i,j in enumerate(p):z=mul(z,Mat[i][j])
  if sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))%2:z=neg(z)
  ans=add(ans,z)
 return ans
def solve(rows,c,saved):
 Mat=[[X[i][j] for j in c] for i in rows]
 R=[]
 for i in rows:
  y=X[i][-1]
  for j,x in saved.items():y=add(y,mul(X[i][j],x))
  R.append(neg(y))
 D=det(Mat)
 if len(D)!=1 or (0,0) not in D:return None
 iv=inv(D[(0,0)])
 V=dict(saved)
 for idx,j in enumerate(c):
  V[j]=scale(det([x[:idx]+[v]+x[idx+1:] for x,v in zip(Mat,R)]),iv)
 return V
V=solve((0,5),(1,2),{0:{(0,1):one}})
assert V is not None
from itertools import combinations
for rs in combinations((1,2,3,4),3):
 vv=solve(rs,(3,4,5),V)
 if vv is None:continue
 for row in X:
  t=row[-1]
  for i,g in vv.items():t=add(t,mul(row[i],g))
  assert not t
 V=vv; break
assert len(V)==6
print('nonzero constant s, even two-row pivot; odd three-row pivot',rs,flush=True)
print('slot terms',[(j,sorted(x)) for j,x in V.items()],flush=True)
dump((rr,bb,list(s),Odd,{j:{k:list(v) for k,v in row.items()} for j,row in V.items()}),open('/tmp/mf25-resonance-active-low-singular-J61-solve.pkl','wb'))
