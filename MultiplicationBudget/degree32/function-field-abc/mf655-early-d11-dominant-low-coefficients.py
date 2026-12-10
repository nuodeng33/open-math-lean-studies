from pathlib import Path
from sympy import QQ, Poly, discriminant, expand, groebner, symbols
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f)
s=f.read_text()
exec(s[:s.index('for key,reg in regs:\n    for label')])
assert expand(D7exact-(-2*d[2]*d[3]+d[2]*Y[3]+d[3]*Y[2]-2*Y[2]*Y[3]/3+Y[5]/3))==0
assert expand(C[3]-(-2*d[3]+Y[3]))==0
assert expand(C[5].subs(d[5],D7exact)-(10*d[2]*d[3]-4*d[2]*Y[3]-4*d[3]*Y[2]+4*Y[2]*Y[3]/3+Y[5]/3))==0
Ri=(-P(J*x)*Q0).rem(D)
U,V=(Ri.nth(j).coeff(J) for j in (5,9))
print(U,V,flush=True)
assert expand(U-(-4*b*p-p**4+6*p*p*r-3*r*r))==0
assert expand(V-2*(b+2*p**3-3*p*r))==0
assert U.subs({p:0,r:1})==-3 and V.subs({p:0,r:0,b:1})==2
u=symbols('u')
A=3*u*u+6*u-7
assert expand(U.subs(b,3*p*r-2*p**3).subs(r,u*p*p)+p**4*A)==0
assert discriminant(A,u)==120
assert Poly(A,u,domain=QQ).is_irreducible
print('MF25_EARLY_D11_DOMINANT_LOW_EXACT_655_OK',flush=True)
