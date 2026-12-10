"""Cross-check the two weighted faces of the same local implicit expansion."""
from pathlib import Path
from sympy import Poly, expand, sympify, symbols
L,P,S,q,d,F,G,Z,f4,f6,f7,f9,kap,b,U = symbols("L0 P0 S0 q0 delta0 f0 g0 z0 w4 w6 w7 w9 wk B U")
variables=(L,P,S,q,d,F,G,Z,f4,f6,f7,f9,kap)
loc={str(x):x for x in (*variables,b,U)}
lo=(2,2,2,3,4,1,1,1,4,5,4,5,5)
hi=(6,8,10,8,18,4,4,4,14,18,14,18,18)
import sys
a=Path(sys.argv[1]) / 'mf841-Lunit-h25-e1-m2-weak-delta-weight/run.log'
c=Path(sys.argv[1]) / 'mf845-Lunit-h25-F9-small-deep-lower-weight/run.log'
def parse(path):
    out={}
    for l in path.read_text().splitlines():
        if "WEIGHTED C5star " not in l: continue
        _,_,n,v=l.split(' ',3)
        out[int(n)]=Poly(sympify(v,locals=loc).expand(),*variables)
    return out
def face(p,w,n):
    return Poly.from_dict({powers:c for powers,c in p.terms() if sum(v*k for v,k in zip(w,powers))==n and c},*variables)
lower,upper=parse(a),parse(c)
assert set(lower)==set(range(1,8)) and set(upper)==set(range(1,25))
assert all(lower[n].is_zero for n in range(1,7))
u_low={w:p.as_expr() for w,p in upper.items() if w<24 and not p.is_zero}
if u_low:
    print("UPPER SUBTARGET TERMS",u_low)
    raise SystemExit(2)
lo_joint=face(face(lower[7],lo,7),hi,24)
hi_joint=face(face(upper[24],hi,24),lo,7)
p=b*(7*L*S*q-6*L*f9-9*U*P**2*q)/6
assert lo_joint==hi_joint==Poly(p,*variables)
print("two weighted endpoints share exactly",lo_joint.as_expr())
