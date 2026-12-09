from pathlib import Path
from sys import argv
argv.append('--pzero')
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
from sympy import Rational
for b0,a,u in [(0,-Rational(3,56),-Rational(3,28)),(Rational(1,2),-Rational(1,24),Rational(29,108)),(-Rational(1,2),-Rational(1,24),Rational(29,108))]:
 h=h9.as_expr().subs({'b':b0})
 v=(3*u+6*a*h-1).cancel()
 print('p=0 r=1 b,h,a,u,prefix residual:',b0,h,a,u,v,flush=True)
