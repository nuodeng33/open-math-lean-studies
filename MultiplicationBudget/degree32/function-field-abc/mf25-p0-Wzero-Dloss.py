"""Reconstruct low-rank data at p0 W=0 and D=0 jointly."""
from pathlib import Path
import sympy as S
from pickle import dump
p=Path(__file__).with_name('mf25-resonance-p0-Wzero-generate.py').read_text()
exec(p[:p.index("print('s-free low determinant")])
z0=S.sqrt(-3)/6
g0,s0=S.symbols('g0 s0')
C=S.QQ.algebraic_field(z0)
def readp(X):
 v=S.Integer(0)
 for (b,g,s,q,t,T),x in X.to_dict().items():
  assert not any((q,t,T))
  v+=S.Rational(int(x.numerator),int(x.denominator))*z0**b*g0**g*s0**s
 return S.Poly(v,g0,s0,domain=C).as_expr()
Dr=S.Poly(readp(D),g0,domain=C)
assert Dr.degree()==1
gfix=S.simplify(-Dr.nth(0)/Dr.nth(1))
def E(P):return S.Poly(readp(P).subs(g0,gfix),s0,domain=C)
print('fixed odd free slot',gfix,'odd pivot',E(W).as_expr(),flush=True)
N0={n:E(x) for n,x in N.items()}
for n,x in N0.items():print('augmentation',n,x.degree(),flush=True)
slope=next(((n,x) for n,x in N0.items() if x.degree()==1),None)
if not slope:
 print('all slopes zero, nonzero constants:',[n for n,x in N0.items() if x],flush=True)
 raise SystemExit(0)
key,x=slope
ss=S.simplify(-x.nth(0)/x.nth(1))
print('s fixed',ss, 'compatible all?',all(not p.eval(ss) for p in N0.values()),flush=True)
dump((free,gfix,key,ss),open(f'/tmp/mf25-p0-Wzero-Dloss-{free}.pkl','wb'))
