"""Good specialization of the two odd finite exceptional fibers."""
from pathlib import Path
from itertools import combinations
from pickle import load
from flint import nmod_poly,fmpz,fmpq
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
for mode,deg in [('rankdrop',5),('t-pivot',9)]:
 q0,B=load(open(f'/tmp/mf25-supra-pone-finite-{mode}-odd{deg}-survivor.pkl','rb'))
 assert len(B)==2
 passed=False
 for pr in range(65537,66000,2):
  if not fmpz(pr).is_prime():continue
  def conv(z):
   v=fmpq(z)
   return int(v.numerator)*pow(int(v.denominator),-1,pr)%pr
  try:
   g=nmod_poly(list(map(conv,q0)),pr)
   BB=[nmod_poly(list(map(conv,z)),pr) for z in B]
  except ValueError:continue
  if g.degree()!=deg or g.gcd(g.derivative()).degree()!=0:continue
  for f,j in g.factor()[1]:
   if f.degree()!=1 or j!=1:continue
   r0=int(-f[0])%pr
   if not BB[1](r0):continue
   b0=(-int(BB[0](r0))*pow(int(BB[1](r0)),-1,pr))%pr
   def ev(z):
    def q0(poly):return sum(conv(v)*pow(b0,j,pr)*pow(r0,k,pr) for (j,k),v in poly.items())%pr
    return q0(z.numer)*pow(q0(z.denom),-1,pr)%pr
   try:
    A=[[ev(m[j][3]),ev(m[j][4]),-ev(coef(R,n)-(C8 if n==3 else K.zero))] for j,n in zip((2,3,4),(11,7,3))]
    H,L=ev(h9),ev(h5)
   except ValueError:continue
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
   sub=dict(zip(syms,(1,r0,b0,H,L,0,0,0,uu,vv,0)))
   sub[fs]=1
   r00={n:Poly(expand(w.subs(sub,simultaneous=True)),qs,ts,modulus=pr) for n,w in raw.items()}
   pol=Poly(r00[23].as_expr(),qs,modulus=pr)
   if pol.degree()!=1:continue
   qv=(-int(pol.nth(0))*pow(int(pol.nth(1)),-1,pr))%pr
   lines=[Poly(f.as_expr().subs(qs,qv),ts,modulus=pr) for n,f in r00.items() if n!=23]
   vv=[int(a.nth(1)*b.nth(0)-a.nth(0)*b.nth(1))%pr for a,b in combinations(lines,2)]
   if any(vv):
    print('PASS',mode,'r degree',deg,'good residue',pr,r0,b0,qv,'affine t inconsistencies',vv,flush=True)
    passed=True;break
  if passed:break
 assert passed,mode
