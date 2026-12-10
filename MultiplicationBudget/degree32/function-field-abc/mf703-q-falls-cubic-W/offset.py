import sys
from pathlib import Path
from math import prod
from sympy import cancel
scope=Path(sys.argv[1])
# Generate all terms with neither late kappa nor lambda, not a truncated jet.
low=(scope/'mf698-q-falls-generic/low.py').read_text()
low=low.replace("p0=Path(__file__).with_name('high.py')",f"p0=Path({str(scope/'mf698-q-falls-generic/high.py')!r})")
low=low.replace("if sum(e)-e[7]<=3","if e[-2:]==(0,0)")
assert "if e[-2:]==(0,0)" in low
low_env={'__file__':str(scope/'mf698-q-falls-generic/high.py')}
exec(low,low_env)
offset={}
exec((scope/'mf697-fast-t-deep/deep-low.py').read_text(),offset)
tang={}
exec((scope/'mf702-q-falls-W-tangent/tangent.py').read_text(),tang)
A,R,P,K,I,J,V,D,W,S,L,K0,U,B=[tang[k] for k in 'A R P K I J V D W S L K0 U B'.split()]
F,G=tang['F'],tang['G']
over={x:0 for n,x in tang['ys'].items() if n not in (2,3,5)}
over.update(tang['X0']); over[W]=0
rename={offset['F']:F,offset['G']:G}
for n,v in low_env['Out'].items():
    assert cancel(v.subs(over,simultaneous=True)-offset['Y'][n].subs(rename,simultaneous=True))==0
print('TRUE_W_ZERO_LOW_ROWS_MATCH',sorted(low_env['Out']),flush=True)
from sympy import Poly
D1=7*F*U-8*G
L0=cancel(tang['y0'].subs({I:offset['i0'].subs(rename,simultaneous=True),J:offset['j0'].subs(rename,simultaneous=True)},simultaneous=True))
v,den=L0.as_numer_denom()
assert den.subs({P:0,R:0,S:0,F:0,G:0},simultaneous=True)==600*B*U
q=cancel(v/D1)
assert q.as_numer_denom()[1]==1
m0=Poly(q,P,S)
assert min(sum(deg) for deg,c in m0.terms())==3
cubic=sum(c*prod(x**a for x,a in zip((P,S),deg)) for deg,c in m0.terms() if sum(deg)==3)
assert cancel(cubic+4*B*(3*F-8)*(5*P**3-15*P**2*S+20*P*S**2-8*S**3))==0
# A nonzero W=0 true shift carries P^5 * Delta. The rational derivative
# has a unit denominator at the closed point before I,J specialization.
den_raw=cancel(tang['y0']).as_numer_denom()[1]
den_origin=cancel(den_raw.subs({P:0,S:0,R:0,F:0,G:0,I:0,J:0},simultaneous=True)/U)
assert den_origin!=0 and not den_origin.free_symbols
print('W_TANGENT_IN_CUBE_TIMES_DELTA',cubic,flush=True)
