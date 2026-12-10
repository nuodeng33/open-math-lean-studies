"""Exact arithmetic checks for the two supplemental notes; not a proof checker."""
from fractions import Fraction as F
import sympy as s

a,z,x,b,y,q,r=s.symbols('a z x b y q r', real=True)
P=(a-1)**2/3+(a-1)*z+z*z
C=P+(a+1)*z**3/(3*a*a)
assert s.simplify(s.integrate((x-a*x-z)**2,(x,0,1))-P)==0
assert s.simplify(s.integrate(x*x,(x,0,-z/a))+s.integrate((x-a*x-z)**2,(x,-z/a,1))-C)==0
for cut,left,right in [(0,C,P),(-a,s.Rational(1,3),C)]:
    for v in [left-right,s.diff(left-right,a),s.diff(left-right,z)]:
        assert s.simplify(v.subs(z,cut))==0
Phi=s.factor(s.integrate(P.subs(z,b-a*y),(y,0,1)) + (a+1)/(3*a*a)*s.integrate((b-a*y)**3,(y,b/a,1)))
assert s.simplify(Phi-((a-1)**2/3+(a-1)*(b-a/2)+b*b-a*b+a*a/3-(a+1)*(a-b)**4/(12*a**3)))==0
assert s.factor(Phi.subs(b,0))==(a*a-3*a+4)/12 or s.simplify(Phi.subs(b,0)-(a*a-3*a+4)/12)==0
# For the symmetric branch beta=q*b, G=E/(2q).
G=(1-q)**2*q*b*b+(1-q)*(P.subs(z,q*b)+q**3*b**3/(3*a))+q*Phi.subs(b,q*b)+r*a*a/3
G0=((a-1)**2+r*a*a)/3
G1=b*b+(a-1)*b-(a-1)**2/3+Phi.subs(b,0)
assert s.simplify(G.subs(q,0)-G0)==0
assert s.simplify(s.diff(G,q).subs(q,0)-G1)==0
a0=1/(1+r); b0=(1-a0)/2
j=s.factor(G1.subs(b,(1-a)/2))
assert s.simplify(j+(2*a-3)*(3*a-1)/12)==0
assert s.simplify(j.subs(a,a0)-(2-r)*(3*r+1)/(12*(1+r)**2))==0
assert s.simplify(-s.diff(j,a).subs(a,a0)*3/(2*(1+r))-(1-11*r)/(8*(1+r)**2))==0
assert s.simplify(s.det(s.Matrix([s.diff(G0,a),s.diff(G1,b)]).jacobian([a,b]))-4*(1+r)/3)==0
print('O51: clipped integrals, C1 joins, symmetric stationary system and two-term expansion verified')
# Explicit global pure margin.
h=F(1,10); p=F(1,10)
assert F(4,5)**3/3>F(1,6)
mean=h-h*h/2; var=h**3/3-h**4/4
assert p*p*var==F(37,12000000)
assert p*p*mean*mean==F(1083,12000000)
assert F(1120,12000000)<F(1,6)
print('O51: exact global-margin constants verified')
# O45 high-sparsity four-atom example: angle delta=0.1, tau=0.5.
# Taylor's alternating bounds at 0.1 imply cos(delta)<1991/2000.
delta=F(1,10); tau=F(1,2); S=F(99999,100000); q0=1-S
assert 1-delta*delta/2+delta**4/24<F(1991,2000)
assert 1-delta*delta/2>4*tau/(1+3*tau)
assert 8*delta*delta<tau*tau and delta<F(1,4)
D=(1-tau)**3-(1-tau/F(1991,2000))**3
assert S**3*D>q0*(2*S+1)**2
assert q0<3*S**3*tau*(1-tau)**2/8704
# Hessian bound: 128+4 sqrt(2)<136.
assert 2<4
# Exact absolute first moment of the difference distribution.
u,Q=s.symbols('u Q', real=True)
assert s.simplify(2*s.integrate(u*Q*(1-Q*u),(u,0,1))-Q*(1-2*Q/3))==0
# The weighted axis integral at cutoff k, 0<=k<=1.
k=s.symbols('k', real=True)
assert s.simplify(s.integrate((1-Q*u)*(u-k)**2,(u,k,1))-((1-Q*k)*(1-k)**3/3-Q*(1-k)**4/4))==0
print('O45: rational witness, angle bounds, localization and curvature comparison verified')
