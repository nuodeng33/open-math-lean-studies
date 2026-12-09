"""Show that the exact U=V intersection is a triple false fiber of the normal chart."""
from pathlib import Path
from pickle import load
from flint import nmod_poly,fmpq_poly
s=Path(__file__).with_name('mf25-strong-even-finite-fast.py').read_text()
exec(s[:s.index('G=[subst')])
root=Path('/tmp/mf25-strong-even-crt')
q=next(v for v,e in load((root/'r-complete-factor.pkl').open('rb')) if len(v)==64)
Q=fmpq_poly(q)
R0=U.resultant(V,'b')
assert R0 and R0.degrees()[0]==0
c=[0]*(int(R0.degrees()[1])+1)
for (i,j),v in R0.to_dict().items():c[int(j)]=v
assert not (fmpq_poly(c)%Q)
print('d63 exact resultant U,V vanishes',flush=True)
target=[A.from_dict(d) for d in load(Path('/tmp/mf25-strong-even-qt-normal-polys.pkl').open('rb'))]
for n,S in zip((17,18,15),target):
 H=F[n]
 g=A.constant(0)
 assert tuple(H.degrees()[2:])==(3,1)
 for (i,j,k,m),v in H.to_dict().items():
  assert k+m<=3
  g+=A.from_dict({(int(i),int(j)):v})*(-V)**int(k)*U**(3-int(k))*Vt**int(m)*Ut**(1-int(m))
 x,rem=divmod(g,U);assert not rem
 assert prim(strip(x,guard*pivot))==S
 print(n,'exact raw/U then only W P L saturation; every term order >=3 in (U,V)',flush=True)
p=65537
qq=nmod_poly([x%p for x in q],p)
assert qq.degree()==63 and qq.gcd(qq.derivative()).degree()==0
def ev(f,r):
 b=[0]*(int(f.degrees()[0])+1)
 for (i,j),c in f.to_dict().items():
  b[int(i)]=(b[int(i)]+int(c.numerator)*pow(int(c.denominator),-1,p)*pow(r,int(j),p))%p
 return nmod_poly(b,p)
for f,m in qq.factor()[1]:
 if f.degree()!=1:continue
 r0=int(-f[0])%p
 u,v=ev(U,r0),ev(V,r0)
 if (u.degree(),v.degree())!=(U.degrees()[0],V.degrees()[0]):continue
 g=u.gcd(v)
 if g.degree()!=1 or g.gcd(u.derivative()).degree()!=0:continue
 b0=int(-g[0])%p
 if not all(ev(P,r0)(b0) for P in [guard,pivot]):continue
 forms=[ev(x,r0) for x in target]
 if not any(x.degree()==y.degrees()[0] for x,y in zip(forms,target)):continue
 assert forms[0].gcd(forms[1]).gcd(forms[2])==g**3
 print('PASS d63 same exact b root, degree cap 3, witness',p,r0,b0,flush=True)
 break
else:raise AssertionError('no usable prime linear root')
