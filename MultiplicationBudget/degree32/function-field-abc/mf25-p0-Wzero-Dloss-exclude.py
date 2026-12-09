"""The normalized remaining high rows force all relevant parameters algebraic."""
from pickle import load
import sympy as S
a,q,t=S.symbols('a0 q0 t0');F=S.QQ.algebraic_field(S.sqrt(-3)/6)
for m in 'kh':
 _,s,H=load(open(f'/tmp/mf25-p0-Wzero-Dloss-high-{m}.pkl','rb'))
 assert s
 P,Q=[S.Poly(H[j],a,q,domain=F).as_expr() for j in (23,19)]
 RR=S.Poly(S.resultant(P,Q,a),q,domain=F)
 assert RR
 gg=S.Poly(P.coeff(a),q,domain=F).gcd(S.Poly(Q.coeff(a),q,domain=F))
 assert gg.degree()==0
 slope=S.expand(H[17]).coeff(t)
 assert slope and not slope.has(q)
 print(m,'degree of q norm',RR.degree(),'joint free-a slopes coprime','t slope scalar unit',flush=True)
