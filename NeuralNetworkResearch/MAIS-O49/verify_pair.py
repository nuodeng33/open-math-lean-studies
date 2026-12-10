"""Exact moment identities and sign certificate for BALANCED-PAIR.md (SymPy)."""
from sympy import Poly, Rational, cancel, diff, integrate, simplify, symbols

a, s, u, x = symbols("a s u x")
q = 1 - s
v = q * (1 + 3*s) / 12
rho = q * (1-q*u)
mminus = q**2 * (1-u)**2/2
mplus = u*rho + mminus
c = s*q/3 + q**2/8 + (s*q/2+q**2/3)*a + q**2*(a**2/4-a**3/6+a**4/24)
h = v + 2*(s*q/2+q**2/6)*a + (s**2+s*q+q**2/2)*a**2 + q*a**3/3 - q**2*a**4/12
assert simplify(c-integrate((u+a)*mplus,(u,0,1))-integrate((a-u)*mminus,(u,0,a))) == 0
assert simplify(h-integrate((u+a)**2*rho,(u,0,1))-integrate((a-u)**2*rho,(u,0,a))-s**2*a**2) == 0
k = 2*diff(c,a)*h-c*diff(h,a)
assert simplify(k.subs(a,0)-q**3*(4*s+1)/72) == 0
assert simplify(k.subs(a,1)+s*q*(3*s+1)/6) == 0
cubics = [
    23*s**3-100*s**2+17*s+12,
    12*s**3-77*s**2+8*s+9,
    18*s**3-165*s**2+7*s+20,
    12*s**3-189*s**2-6*s+23,
    3*s**3-122*s**2-13*s+12,
]
coefficients = [
    q**2*(4*s+1)/72, cubics[0]/72, *(p/12 for p in cubics[1:]),
    (3*s+1)*(1-7*s)/6, -s*(3*s+1)/6,
]
transformed = Poly(cancel(k.subs(a,x/(1+x))*(1+x)**7/q),x)
assert transformed.degree() == 7
for i, coeff in enumerate(coefficients):
    assert simplify(transformed.nth(i)-coeff) == 0
for p, low in zip(cubics,[47,41,37,33,26]):
    assert p.subs(s,Rational(low,100)) > 0 > p.subs(s,Rational(low+1,100))
    assert p.subs(s,0) > 0 > p.subs(s,1)
    assert max(diff(p,s,2).subs(s,j) for j in (0,1)) < 0
assert simplify(2*s*q*integrate((u-q)**2/4,(u,q,1))-q*s**4/6) == 0
print("PASS: independent mixture integrals, degree-seven coefficients, root brackets, clipping gain")
