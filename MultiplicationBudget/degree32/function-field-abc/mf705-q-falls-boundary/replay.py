from sympy import Rational, symbols, cancel, expand, factor, Poly, QQ
P,q,U,delta,M,z=symbols('P q U delta WDelta z')
C=5*P**3-15*P**2*q+20*P*q**2-8*q**3
A=3*(P-q)**2+q**2
lc=Rational(32,600)
hc=-5*lc
assert lc==Rational(4,75) and hc==-Rational(4,15)
hl=-40*delta*A+hc*M*(P-q)*C
ll=48*(P-q)*delta/U+lc*M*C/U
d0=-M*(P-q)*C/(150*A)
assert cancel(hl.subs(delta,d0))==0
assert cancel(ll.subs(delta,d0)-4*M*C*(q*q-3*(P-q)**2)/(75*U*A))==0
assert C.subs(P,0)==-8*q**3 and C.subs(q,0)==5*P**3 and C.subs(q,P)==2*P**3
Cp=Poly(C.subs({P:1,q:z}),z,domain=QQ)
assert Cp.is_irreducible
print('MF705_BOUNDARY_SQUARECLASS',factor(ll.subs(delta,d0)),flush=True)
print('MF705_STRICT_CONE_CUBIC',Cp.as_expr(),flush=True)
