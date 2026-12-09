"""Exact dimension test over the normalized b-quadratic, with no parity assumption."""
import sympy as S
from flint import ctx
from pickle import load,dump
from sys import argv
ctx.threads=1
mode=argv[1] if len(argv)>1 else 'k'
ns,P,W,D,H,G,V=load(open(f'/tmp/mf25-resonance-p0-Wzero-project-{mode}.pkl','rb'))
b0=S.sqrt(-3)/6
g,s,q,t,tau=S.symbols('g s q t tau')
F=S.QQ.algebraic_field(b0)
def ev(N):
 out={}
 for (b,k,j,l,x,y),v in N.items():
  assert not any((j,x,y))
  u=S.Rational(int(v.numerator),int(v.denominator))*b0**b
  out[k,l]=out.get((k,l),F.zero)+F.from_sympy(u)
 return S.Poly.from_dict(out,(g,q),domain=F)
K=ev(G)
def sat(A,B):
 while A and (x:=A.gcd(B)).total_degree()>0:A=A.exquo(x)
 return A
R=[sat(ev(V[n]),K) for n in (19,18,15)]
C=R[0].gcd(R[1]).gcd(R[2])
print('exact high polynomial degrees',[x.total_degree() for x in R],
      'common g/q factor profile',[(x.degree(g),x.degree(q),e) for x,e in C.factor_list()[1]],flush=True)
