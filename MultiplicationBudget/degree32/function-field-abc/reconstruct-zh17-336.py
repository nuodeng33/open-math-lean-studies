from fractions import Fraction
from pathlib import Path
from sympy import Poly, symbols
import json,sys,time
mod=10009
U=symbols('u')
data=json.loads(Path(sys.argv[1]).read_text())
def source(n,d=data):
 ts=[(i,j,Fraction(c)) for i,j,c in d[n]]
 db=max(i for i,j,c in ts); dr=max(j for i,j,c in ts)
 mat=[[0]*(dr+1) for _ in range(db+1)]
 for i,j,c in ts:
  mat[db-i][dr-j]=int(c.numerator)*pow(int(c.denominator),-1,mod)%mod
 return db,dr,mat
def ev(mat,r):
 return [sum(0 for _ in ())] if not mat else [horner(a,r) for a in mat]
def horner(a,r):
 v=0
 for b in a:v=(v*r+b)%mod
 return v
A,B=source('z'),source('h17',json.loads(Path(sys.argv[3]).read_text()))
degree=A[0]*B[1]+B[0]*A[1]
p=mod
assert degree+5<p
def cell(r):
 a,b=ev(A[2],r),ev(B[2],r)
 if not a[0] and not b[0]:return 0
 P=Poly.from_list(a,U,modulus=p);Q=Poly.from_list(b,U,modulus=p)
 if P.is_zero or Q.is_zero:return 0
 if a[0] and b[0]:f=1
 elif a[0]:f=pow(a[0], B[0]-int(Q.degree()), p)
 else:f=pow((-1)**B[0]*b[0], A[0]-int(P.degree()), p)
 return int(P.resultant(Q))*f%p
s0=time.monotonic()
y=[]
for j in range(degree+1):
 y.append(cell(j))
 if j%512==0:print('331 precision degree bound',degree,'evaluations',j,'seconds',round(time.monotonic()-s0,1),flush=True)
dif=y
invs=1
new=[]
for k in range(len(y)):
 new.append(dif[0]*invs%p)
 dif=[(dif[j+1]-dif[j])%p for j in range(len(dif)-1)]
 invs=invs*pow(k+1,-1,p)%p
out=[]
for i in range(len(new)-1,-1,-1):
 if out:
  old=out
  out=[(new[i]-i*old[0])%p]+[(old[j-1]-i*old[j])%p for j in range(1,len(old))]+[old[-1]]
 else:out=[new[i]]
for i in range(degree+1,degree+5):assert horner(out[::-1],i)==cell(i)
R=Poly.from_list(out[::-1],U,modulus=p)
print('331 projection over GF(10009) degree',R.degree(),'squarefree kernel degree',R.sqf_part().degree(),flush=True)
Path(sys.argv[2]).write_text(json.dumps([int(x)%p for x in R.all_coeffs()]))
