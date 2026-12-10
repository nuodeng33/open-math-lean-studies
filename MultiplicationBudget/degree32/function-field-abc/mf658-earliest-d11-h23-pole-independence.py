from pathlib import Path
import sys
from sympy import Poly, expand
rdir=Path(__file__).resolve().parent
sys.argv[1:]=[str(rdir)]
code=(rdir/'mf506-early-both-weights.py').read_text()
exec(code[:code.index("Q,Q3,T=(1,0)")])
F=expand(H[23].subs(d[5],D7exact))
P=Poly(F,q,t)
assert P.monoms()==[(1,0),(0,0)]
Q=-80*d[2]*d[3]+30*d[2]*Y[3]+30*d[3]*Y[2]-32*Y[2]*Y[3]/3-2*Y[5]/3
assert expand(P.coeff_monomial(q)-Q)==0
print('original H23 has no t and unique q coefficient:',Q)
print('MF25_EARLIEST_D11_H23_ARBITRARY_T_SHALLOW_Q_658_OK')
