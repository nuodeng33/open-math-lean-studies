"""Exact symbolic checks for MAIS-O48, O49, O51. Not a full proof checker.
Requires SymPy. No sampling, numerical quadrature or solver tolerances.
"""
import sympy as s
S, t, z, I, lam, eps, x, y = s.symbols('S t z I lam eps x y', real=True)
q = 1-S
mu = q/2
v = q*(1+3*S)/12

def eq(a,b):
    assert s.simplify(a-b) == 0, (a,b)

# O49: direct integration of the three nonzero mixture events.
C = 2*S*q*s.integrate(x*x,(x,0,1)) + 2*q*q*s.integrate(s.integrate(x*(x-y),(y,0,x)),(x,0,1))
D = 2*S*q*s.integrate(x*x,(x,0,1)) + 2*q*q*s.integrate(s.integrate((x-y)**2,(y,0,x)),(x,0,1))
eq(C,2*S*q/3+q*q/4)
eq(D,2*v)
L = 2*q/3-2*C*t+D*t*t
T = (3+5*S)/(2*(1+3*S))
eq(s.diff(L,t).subs(t,T),0)
eq(L.subs(t,1),q*q/3)
eq(L.subs(t,1)-L.subs(t,T),q**3/(24*(1+3*S)))
eq(L.subs({S:s.Rational(1,2),t:s.Rational(11,10)}),s.Rational(13,160))
eq(L.subs({S:s.Rational(1,2),t:s.Rational(21,20)**2}),s.Rational(62401,768000))
assert s.Rational(62401,768000)<s.Rational(1,12)
eq(L.subs(t,T),q*q*(25*S+7)/(24*(1+3*S)))
# O51: local directional coefficient after minimizing over the stored-feature slope.
Hplus = q*v+q*(z-mu)**2/4+S*q*(1-z)**3/3
Hminus = q*v+q*(z-mu)**2/4+S*S*z*z+S*q*z**3/3
eq(s.diff(Hplus,z).subs(z,s.Rational(1,2)),0)
Hp = s.factor(Hplus.subs(z,s.Rational(1,2)))
eq(Hp,q*(4+10*S-9*S*S)/48)
eq(v-Hp,q*S*(2+9*S)/48)
eq(s.diff(Hminus,z),S*q*z*z+(q/2+2*S*S)*z-q*q/4)
Z = (s.sqrt(10)-3)/2
Hm = s.simplify(Hminus.subs({S:s.Rational(1,2),z:Z}))
assert bool(Hm<Hp.subs(S,s.Rational(1,2)))
eq((v.subs(S,s.Rational(1,2))-Hm)/2,(80*s.sqrt(10)-235)/768)
# O48: covariance of the orthogonal rank-one projection and clipping gain at (0,0).
a=s.Matrix([1,eps]); P=a*a.T/(1+eps**2)
for entry in P*P-P: eq(entry,0)
eq(s.trace(P),1)
M=s.Matrix([mu,mu]); Y0=M-P*M
eq(Y0[0],-mu*eps*(1-eps)/(1+eps**2))
eq(S*S*Y0[0]**2,S*S*mu*mu*eps**2*(1-eps)**2/(1+eps**2)**2)
print('PASS: O49 mixture integrals and all-S perturbation coefficient')
print('PASS: O51 local coefficients and exact S=1/2 threshold')
print('PASS: O48 projection and positive clipping gain')
