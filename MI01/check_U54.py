"""U54. Rational polynomial replay, SymPy 1.14."""
import sympy as S
h,l,r,z,x = S.symbols("h l rho z x")
k = r*h*l
ux = h**3*x**4+2*h*k*x**3+l*k*x**2
vx = l**3+2*l*k*x+h*k*x**2
Tx = h**2*x**3+(h*l+k)*x**2+l**2*x
u,v,T = [f.subs(x,1) for f in (ux,vx,Tx)]
U,V,Y = [f.diff(x).subs(x,1) for f in (ux,vx,Tx)]
# E(z) is det-cleared: g_mis >= w.
E = S.expand((v*Y-T*V-T*v)*z**2+(u*V-v*U+2*k*T**2)*z+k*(T*U-u*Y-u*T))
assert S.expand(E.coeff(z,2)-h*l**2*(1-r)*(h**2*r+2*h*l+l**2))==0
d=4*h**2+2*h*l+l**2+2*k
z2=(8*h**3+(8*h+2*l)*k)/d
assert S.cancel(z2-ux.subs(x,2)/Tx.subs(x,2)) == 0
N=S.cancel(-d**2*E.subs(z,z2)/(h**3*l**2*(1-r)))
lo=(32*h**3*l**3-(16*h**6+80*h**5*l+60*h**4*l**2+108*h**3*l**3)*r
    -(104*h**4*l**2+12*h**3*l**3+104*h**2*l**4+24*h*l**5+l**6)*r**2
    -32*h**3*l**3*r**3)
assert min(S.Poly(N-lo,h,l,r,domain=S.QQ).coeffs())>0
u0=S.Rational(3,2)
assert 16*u0**3+80*u0**2+60*u0+108 <= 432
assert 208*u0+12+24*u0**2+u0**3 < 400
assert 32-S.Rational(432,25)-S.Rational(400,625)-S.Rational(32,15625)>0
print("slope, x=2 evaluation, nonnegative remainder and margins PASS")
