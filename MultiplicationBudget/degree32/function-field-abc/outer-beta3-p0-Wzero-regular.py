from sympy import QQ,Poly,groebner,symbols,sqrt,Rational,expand
from pickle import load
from functools import reduce
g,s,q,t,tau,w=symbols('g s q t tau w')
b0=sqrt(-3)/6; K=QQ.algebraic_field(b0); bb=K.from_sympy(b0)
def p(F):
 out={}
 for e,a in F.items():
  j,*v=map(int,e); out[tuple(v)]=out.get(tuple(v),K.zero)+K.convert(Rational(str(a)))*bb**j
 return Poly.from_dict(out,(g,s,q,t,tau),domain=K).as_expr()
def c(F,x,i):return expand(F).coeff(x,i)
for free in 'kh':
 ns,W,A,D,H=load(open(f'/tmp/mf25-outer-p0-Wzero-exact-high-{free}.pkl','rb'))
 assert not p(W)
 G=expand(p(A)*p(D)*s)
 assert G and not G.has(q,t,tau)
 P={n:p(F) for n,F in H.items()}
 for mode in ('qfast','tfast','qintegral','critical'):
  F={n:c(P[n],q,1) if mode!='qintegral' else P[n] for n in (19,23)}
  for n in (17,18,15):
   X=c(c(P[n],t,0),q,3);Y=c(P[n],t,1)
   F[n]=X if mode=='qfast' else (Y if mode!='critical' else X+t*Y)
  assert all(not U.has(tau) for U in F.values())
  order=[w]+([q] if mode=='qintegral' else ([t] if mode=='critical' else []))+[g,s]
  B=groebner([*F.values(),w*G-1],*order,domain=K,order='lex')
  kept=[b for b in B if not b.has(*order[:-2])]
  C=groebner(kept,g,s,domain=K,order='lex')
  assert C.contains(Rational(1)),(free,mode)
  print(free,mode,'basis',len(B),'g/s basis',len(C),'unit',C.contains(Rational(1)),'finite',C.is_zero_dimensional,flush=True)
