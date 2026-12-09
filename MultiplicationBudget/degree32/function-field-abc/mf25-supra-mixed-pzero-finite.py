"""Pair of complementary low normalizations for a bounded mixed p=0 chart."""
from pathlib import Path
from pickle import load
from sympy import symbols,Poly,QQ,groebner,expand,cancel,gcd
from flint import ctx,fmpq,fmpq_poly,fmpq_mpoly_ctx
from itertools import combinations
ctx.threads=1
F=symbols('F')
s=Path(__file__).with_name('mf25-strong-even-q-pole-leading.py').read_text()
head=s[:s.index('for n,g in [(23,3)')]
head=head.replace('C[s,g]=-coeff(s,g)', 'C[s,g]=(F if (s,g)==(5,3) else 0)-coeff(s,g)')
exec(head)
S=symbols('S')
B=fmpq_mpoly_ctx.get(('b','q'))
def cv(x):return B.from_dict({k:fmpq(int(c.p),int(c.q)) for k,c in Poly(x,b,q,domain=QQ).terms()})
def cvp(x):return fmpq_poly([fmpq(int(c.p),int(c.q)) for c in reversed(Poly(x,b,domain=QQ).all_coeffs())])
def rat(e):
 def P(z):return sum(v*b**I[0] for I,v in z.items())
 return P(e[0])/P(e[1])
def num(z):return cancel(z).as_numer_denom()[0]
W=12*b*b+1;h0=(4*b*b+3)/W;k0=-16*b/(3*W)
raw={n:coeff(32-n,i) for n,i in [(17,1),(23,3),(19,3),(18,2),(15,3)]}
piv={}
for drop in (1,0):
 rows,D0=load(open(f'/tmp/mf25-supra-mixed-pzero-affine-{drop}.pkl','rb'))
 piv[drop]=num(rat(D0))
 sub={p:0,r:1,Y:0,F:1,h:h0,k:k0}
 sub.update({w:rat(z[0])+S*rat(z[1]) for w,z in zip((a,l,i,u,v),rows)})
 rows={n:cancel(f.subs(sub,simultaneous=True)) for n,f in raw.items()}
 Gcheck=gcd(piv[drop],W)
 if not drop:
  assert Poly(gcd(piv[1],piv[0]),b).degree()==0
 if drop==1:
  assert piv[drop].subs(b,0)!=0
  G=groebner([num(z.subs(b,0)) for z in rows.values()],t,q,S,domain=QQ)
  print('b=0 exact basis',[g.as_expr() for g in G.polys],flush=True)
  assert [g.as_expr() for g in G.polys]==[t,q,S]
 tau=cancel(-rows[17].subs(t,0)/rows[17].diff(t))
 E=[Poly(num(z.subs(t,tau)),S) for n,z in rows.items() if n!=17]
 assert all(f.degree()<=1 for f in E)
 guard=b*W*piv[drop];gu=cv(guard)
 polys=[]
 for x,y in combinations(E,2):
  G=cv(num(x.nth(1)*y.nth(0)-y.nth(1)*x.nth(0)))
  if not G:continue
  while (f:=G.gcd(gu)).total_degree()>0:G=G//f
  polys.append(G)
 print('low pivot mode',drop,'candidate b,q degrees',[x.degrees() for x in polys],flush=True)
 g=fmpq_poly()
 for x,y in combinations(sorted(polys,key=lambda z:z.total_degree()),2):
  R=x.resultant(y,'q')
  if not R:continue
  z=[0]*(int(R.degrees()[0])+1)
  for (ib,jq),c in R.to_dict().items():
   assert jq==0;z[int(ib)]=c
  g=g.gcd(fmpq_poly(z))
  if g.degree()==0:break
 while (x:=g.gcd(cvp(guard))).degree()>0:g=g//x
 print('mode',drop,'exact saturated b support',g.factor(),flush=True)
 if g.degree()>0:
  from sympy import Rational
  for f,e in g.factor()[1]:
   assert f.degree()==1
   z=-f[0]/f[1]
   b0=Rational(int(z.numerator),int(z.denominator))
   assert guard.subs(b,b0)!=0
   test=groebner([num(w.subs(b,b0)) for w in rows.values()],t,q,S,domain=QQ)
   polys=[x.as_expr() for x in test.polys]
   print('mode',drop,'exact finite fiber at',b0,polys,flush=True)
