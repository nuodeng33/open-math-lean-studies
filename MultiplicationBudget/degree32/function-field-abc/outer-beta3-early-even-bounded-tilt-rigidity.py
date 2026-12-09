"""Bounded mixed rigidity without discarding the lowest tilt coefficient."""
from pathlib import Path
from sympy import linear_eq_to_matrix, gcd, fraction, together
exec(Path(__file__).with_name('outer-beta3-early-even-bounded-low-rigidity.py').read_text())
Xc,Yc,Lc=symbols('Xc Yc Lc')
def reduce_even(f):
    return cancel(rep(f.subs(h,ho),ev).subs(J0,(U*r-Lc)/8))
R3g,R11g=map(reduce_even,(L3,L11))
P=2880*Xc**3-2992*Xc**2-2676*Xc+2619
Pc=2880*b**6-2992*b**4*r**3-2676*b**2*r**6+2619*r**9
assert cancel(linear_eq_to_matrix([R3g,R11g],[Lc,k])[0].det()
              +4*a**2*b*Pc/(9*r*D**2))==0
assert cancel(R11g.subs(b,0)+Q(16,3)*a*r*Lc)==0
H23g,H19g=[reduce_even(high(j).subs(v,VV)) for j in (23,19)]
assert cancel(H23g.subs(b,0)-2*a*(45*Lc*q-2*k*r)/(3*r))==0
def rd(f):
    return cancel(rep(f.subs(h,ho).subs(i,i0).subs(a,0).subs(J0,(U*r-Lc)/8),se))
assert rd(L3)==162*k*l*z**4
assert rd(L11)==expand(3*l*z*(-Lc+45*k*z))
# Homogeneity (r,b,q,k)=(s²r,s³b,sq,s⁻¹k) with L,a fixed.
# U cancels from the four transformed forms. Work without any extension.
s=symbols('s',nonzero=True)
for f,w in [(R3g,4),(R11g,2),(H23g,-1),(H19g,0)]:
    assert not f.has(U,J0)
    assert cancel(rep(f,{r:s**2*r,b:s**3*b,q:s*q,k:k/s})-s**w*f)==0
sf={r:Xc,b:Xc**2}
def norm(f):
    return cancel(rep(f.subs(k,Yc*r*Lc/b),sf).subs(a,1))
assert cancel(norm(R3g)+Lc*Xc**2*(Yc*(1152*Xc**2-256*Xc-552)-64*Xc**2+4*Xc+39)/(3*(4*Xc+3)))==0
E=144*Xc**2-32*Xc-69
assert gcd(P,E)==1 and gcd(P,4*Xc-3)==1
Y0=(64*Xc**2-4*Xc-39)/(8*E)
A=cancel(norm(H23g).subs(Yc,Y0)/Lc)
assert cancel(Poly(A,q).nth(1)-30*(4*Xc-3)**2/(Xc*E))==0
Q0=solve(A,q)[0]
num,den=fraction(cancel(norm(H19g).subs({Yc:Y0,q:Q0})/Lc))
assert gcd(P,den)==1
assert gcd(P,num)==1
assert resultant(P,num,Xc)==-2903486490803092612356765513972449280
assert expand(rep(LL[9],baseline))==0
print('246: exact early rows force the bounded odd baseline without assuming a higher tilt order.')
