"""Projective test over a good specialization of the exact p=0 low singular locus."""
from pathlib import Path
from flint import nmod_poly,fmpz_poly,fmpz
from sympy import symbols,Poly,groebner,expand,GF
F=symbols('F')
ss=Path(__file__).with_name('mf25-q-pole-leading.py').read_text()
sh=ss[:ss.index('for n,g in [(23,3)')]
sh=sh.replace('(Y if (s,g)==(2,2) else 0)-coeff','(F if (s,g)==(5,3) else 0)-coeff')
exec(sh)
sp_h,sp_k,sp_a,sp_l,sp_i,sp_u,sp_v=h,k,a,l,i,u,v
p_sym,r_sym,b_sym=p,r,b
hc={n:coeff(32-n,g) for n,g in [(17,1),(18,2),(23,3),(19,3),(15,3)]}
Qsym,Tsym=q,t
Fsym,Ysym=F,Y
S=symbols('S')
base=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(base[:base.index('from sympy import groebner')])
S=symbols("S")
Z0=(x**27).rem(d)
C27=[K.zero,K.zero,coef(Z0,11),coef(Z0,7),coef(Z0,3)-C8]
pd=[63,0,2556,0,-1712,0,2880]
pold=fmpz_poly(pd)
fac=pold.factor()[1]
print('exact b singular factors:',[(x.degree(),m) for x,m in fac],flush=True)
assert [(x.degree(),m) for x,m in fac]==[(6,1)]
for P in range(65537,65800,2):
 if not fmpz(P).is_prime():continue
 gf=GF(P); q,t=Qsym,Tsym
 fp=nmod_poly([j%P for j in pd],P)
 if fp.degree()!=6 or fp.gcd(fp.derivative()).degree()!=0:continue
 for f,e in fp.factor()[1]:
  if f.degree()!=1:continue
  b0=int(-f[0])%P
  if (b0*(12*b0*b0+1))%P==0:continue
  def E(z):
   def pval(y):return sum(int(x.numerator)*pow(int(x.denominator),-1,P)*pow(b0,j,P) for (j,),x in y.items())%P
   return pval(z.numer)*pow(pval(z.denom),-1,P)%P
  A=[[E(y) for y in row[:5]]+[E(z),E(row[5])] for row,z in zip(m,C27)]
  cr=[];cx=0
  for j in range(6):
   cand=next((k for k in range(cx,5) if A[k][j]),None)
   if cand is None:continue
   A[cx],A[cand]=A[cand],A[cx]
   A[cx]=[z*pow(A[cx][j],-1,P)%P for z in A[cx]]
   for k in range(5):
    if k!=cx:A[k]=[(a-A[k][j]*v)%P for a,v in zip(A[k],A[cx])]
   cr.append(j);cx+=1
   if cx==5:break
  if cx!=5 or 5 not in cr:continue
  j=next(j for j in range(6) if j not in cr)
  X=[S]*6
  for row,J in zip(A,cr):X[J]=row[-1]-row[j]*S
  aval,lval,ival,uval,vval,Fval=X
  ff=Poly(Fval,S,modulus=P)
  if ff.degree()!=0:continue
  Fval=int(ff.nth(0))
  H,E5=E(h9),E(h5)
  if not (Fval and H and E5):continue
  def gp(e):return Poly(expand(e),q,t,S,modulus=P).as_expr()
  sub={sp_h:H,sp_k:E5,sp_a:aval,sp_l:lval,sp_i:ival,sp_u:uval,sp_v:vval,
      p_sym:0,r_sym:1,b_sym:b0,Fsym:Fval,Ysym:0}
  r0={n:gp(e.subs(sub,simultaneous=True)) for n,e in hc.items()}
  pole=[120*aval*H+Fval,uval-6*aval*H-2*Fval*pow(5,-1,P),H*(H*H+lval)-aval*E5]
  poly_pole=[Poly(x,S,modulus=P) for x in pole]
  if all(x.degree()==0 for x in poly_pole):continue
  g=poly_pole[0].gcd(poly_pole[1]).gcd(poly_pole[2])
  if g.degree()!=0:continue
  a0=Poly(r0[17],t,q,S,modulus=P)
  coef=int(a0.coeff_monomial(t))
  if not coef:continue
  t0=gp(-r0[17].subs(t,0)*pow(coef,-1,P))
  eq=[Poly(gp(f0.subs(t,t0)),q,S,modulus=P) for n,f0 in r0.items() if n!=17]
  deg=[(3 if n in (18,19) else 4 if n==15 else 1,1) for n in r0 if n!=17]
  assert all(a.degree(q)<=d and a.degree(S)<=e for a,(d,e) in zip(eq,deg))
  Bs=[groebner([a.as_expr() for a in eq],q,S,modulus=P),
      groebner([a.coeff_monomial(q**d)+S*a.coeff_monomial(q**d*S) for a,(d,e) in zip(eq,deg)],S,modulus=P),
      groebner([sum(a.coeff_monomial(q**i*S)*q**i for i in range(d+1)) for a,(d,e) in zip(eq,deg)],q,modulus=P)]
  corner=any(a.coeff_monomial(q**d*S) for a,(d,e) in zip(eq,deg))
  print('candidate',P,b0,Fval,'free-index',j,'projective bases',[B.polys==[Poly(1,*B.gens,modulus=P)] for B in Bs],corner,flush=True)
  if all([len(B.polys)==1 and B.polys[0].as_expr()==1 for B in Bs])+0 and corner:
   print('PASS p=0 singular, all q/t valuation cases and projective q,S checks',flush=True)
   raise SystemExit
raise AssertionError('no good projective witness')
