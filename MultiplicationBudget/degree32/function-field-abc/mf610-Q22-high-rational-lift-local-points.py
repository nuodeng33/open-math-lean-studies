#!/usr/bin/env python3
"""Generic high-jet recovery pivots and exact local Q22 Hensel sections."""
from pathlib import Path
p=Path(__file__).resolve().parent
src=p/'mf607-Q22-projection-and-infinity.py'
s=src.read_text()
exec(compile(s[:s.index('\nR0=')],str(src),"exec"))

for g in out[:2]:
    pol=Poly(g,L)
    assert pol.degree()==6 and pol.LC()==-1215
    assert expand(g.subs(L,-2*Pp-S0-Rational(1,3))-72*S0*quad**3)==0
assert expand(Q.subs(K,3-2*Pp)-4*quad)==0
assert expand(H[0].coeff(W)-3*(K+2*Pp-3))==0
print("degree-six unit leading pivots and no denominator/h17 failure on Q22",flush=True)

def vp(c,p):
    c=abs(int(c))
    assert c
    v=0
    while c%p==0:c//=p;v+=1
    return v
T0=symbols('T0')
F=Q22.clear_denoms()[1].primitive()[1]
for p,P0,u,v,c0,r0,d0 in [(2,4,1,32,8,1,1),(3,3,0,1,0,1,1),(5,2,0,1,0,2,3),(7,3,0,1,0,4,6)]:
    f=Poly(F.as_expr().subs({Pp:P0,S0:u+v*T0}),T0)
    assert min(vp(a,p) for a in f.all_coeffs() if a)==c0
    g=Poly(f.as_expr()/p**c0,T0,modulus=p)
    assert g.eval(r0)%p==0 and g.diff().eval(r0)%p==d0
    print("Hensel chart p,P,S-shift,scale,p-content,root,derivative:",
          p,P0,u,v,c0,r0,d0,flush=True)
print("MF25_Q22_HIGH_RATIONAL_LIFT_LOCAL_POINTS_610_OK")
