"""Exact p=0 two-dimensional leading compatibility, then a good-prime fiber."""
from pathlib import Path
from flint import nmod_poly,fmpz
from sympy import symbols,Poly,expand
F=symbols('F')
s=Path(__file__).with_name('mf25-strong-even-q-pole-leading.py').read_text()
head=s[:s.index('for n,g in [(23,3)')]
head=head.replace('C[s,g]=-coeff(s,g)', 'C[s,g]=(F if (s,g)==(5,3) else 0)-coeff(s,g)')
exec(head)
qs,ts,fs=q,t,F
syms=(p,r,b,h,k,a,l,i,u,v,Y)
raw={n:coeff(32-n,g) for n,g in [(17,1),(23,3),(19,3),(15,3)]}
ss=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(ss[:ss.index('from sympy import groebner')])
R=(x**27).rem(d)
for pr in range(65537,65700,2):
 if not fmpz(pr).is_prime():continue
 p0=nmod_poly([3,0,4],pr)
 for f,j in p0.factor()[1]:
  if f.degree()!=1 or j!=1:continue
  b0=int(-f[0])%pr
  def ev(z):
   def q0(poly):return sum(int(v.numerator)*pow(int(v.denominator),-1,pr)*pow(b0,j,pr) for (j,),v in poly.items())%pr
   return q0(z.numer)*pow(q0(z.denom),-1,pr)%pr
  A=[[ev(m[j][3]),ev(m[j][4]),-ev(coef(R,n)-(C8 if n==3 else K.zero))] for j,n in zip((2,3,4),(11,7,3))]
  from itertools import combinations
  ans=None
  for j,k0 in combinations(range(3),2):
   a1,b1,c1=A[j];a2,b2,c2=A[k0]
   d0=(a1*b2-a2*b1)%pr
   if d0:
    uu=(c1*b2-c2*b1)*pow(d0,-1,pr)%pr
    vv=(a1*c2-a2*c1)*pow(d0,-1,pr)%pr
    ans=(uu,vv);break
  if not ans:continue
  uu,vv=ans
  assert all((a*uu+b*vv-c)%pr==0 for a,b,c in A)
  H,L=ev(h9),ev(h5)
  if H or not L or (5*uu-2)%pr==0:continue
  sub=dict(zip(syms,(0,1,b0,H,L,0,0,0,uu,vv,0)))
  sub[fs]=1
  r00={n:Poly(expand(w.subs(sub,simultaneous=True)),qs,ts,modulus=pr) for n,w in raw.items()}
  slope=int(r00[17].coeff_monomial(ts))
  if not slope:continue
  s0=-pow(slope,-1,pr)*r00[17].as_expr().subs(ts,0)
  eq=[Poly(v.as_expr().subs(ts,s0),qs,modulus=pr) for n,v in r00.items() if n!=17]
  g=eq[0].gcd(eq[1]).gcd(eq[2])
  print('p0 witness',pr,b0,uu,vv,'q degrees',[v.degree() for v in eq], 'gcd',g.degree(),flush=True)
  if g.degree()==0 and eq[0].degree()==1:
   print('PASS all original p0 pole and finite cases',flush=True);raise SystemExit
raise AssertionError('no usable p0 witness')
