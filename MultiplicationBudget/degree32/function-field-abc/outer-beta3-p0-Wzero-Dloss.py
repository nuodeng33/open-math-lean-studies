from pickle import load
from sympy import symbols,sqrt,QQ,Poly,expand,groebner,Rational
a,q,t=symbols('a0 q0 t0');F=QQ.algebraic_field(sqrt(-3)/6)
def c(P,x,i):return expand(P).coeff(x,i)
for free in 'kh':
 _,s,H=load(open(f'/tmp/mf25-p0-Wzero-Dloss-high-{free}.pkl','rb')); assert s
 H[15]=Poly(H[15]+t*H[23],a,q,t,domain=F).as_expr()
 for mode in ('qfast','tfast','qintegral','critical'):
  X={n:c(H[n],q,1) if mode!='qintegral' else H[n] for n in (19,23)}
  for n in (17,18,15):
   C=c(c(H[n],t,0),q,3);T=c(H[n],t,1)
   X[n]=C if mode=='qfast' else (T if mode!='critical' else C+t*T)
  order=([q] if mode=='qintegral' else ([t] if mode=='critical' else []))+[a]
  B=groebner(list(X.values()),*order,domain=F,order='lex')
  P=groebner([f for f in B if not f.has(*order[:-1])],a,domain=F,order='lex')
  assert P.contains(Rational(1)),(free,mode)
  print(free,mode,'basis',list(P),'finite',P.is_zero_dimensional,flush=True)
