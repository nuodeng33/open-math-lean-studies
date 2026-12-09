"""Lose high17 t slope over the b²=-1/12 field."""
from pathlib import Path
s=Path(__file__).with_name('mf25-p0-Wzero-regular-dimensional.py').read_text()
exec(s[:s.index('K=ev(G)')])
def hypo(D,j):
 return ev({i[:4]+(0,)+i[5:]:a for i,a in D.items() if i[4]==j})
T=hypo(H[17],1);P=hypo(H[17],0)
print('t slope',T.as_expr(),flush=True)
if T.degree(g)==1 and T.degree(q)==0:
 gv=-T.coeff_monomial(1)/T.coeff_monomial(g)
 print('g value',gv,flush=True)
 g0=S.Poly(P.as_expr().subs(g,gv),q,domain=F)
 print('intercept after g',g0.as_expr(),flush=True)
 H0=g0
 for n in (23,19):
  for j in (0,1):
   x=ev({i[:2]+(0,)+i[3:]:v for i,v in H[n].items() if i[2]==j})
   H0=H0.gcd(S.Poly(x.as_expr().subs(g,gv),q,domain=F))
 print('all s coefficients/intercepts and high17 q gcd',H0.degree(),flush=True)
elif T.degree(g)==0 and T:
 print('t slope constant unit',flush=True)
