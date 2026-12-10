"""Exact symbolic/rational checks of the O45/O51 transition-layer notes.
Not a proof checker for the compactness, asymptotic or convexity arguments.
"""
import sympy as sp
R=sp.Rational
# O51: exact clipped integral at zero bias on the critical segment.
t,k,a,c,z,x,y=sp.symbols('t k a c z x y', positive=True)
P=lambda a,z:(a-1)**2/3+(a-1)*z+z**2
C=lambda a,z:P(a,z)+(a+1)*z**3/(3*a**2)
assert sp.simplify(sp.integrate(C(a,z),(z,-a,0))/a-(a*a-3*a+4)/12)==0
A=1/(1+t*t); D=t*t*A; c0=t*A
phiA=sp.integrate(C(A,z),(z,-c0,0))/c0
phiD=(sp.integrate(C(D,z),(z,-D,0))+(c0-D)/3)/c0
assert sp.factor(phiD-(R(1,3)+t*D*(D-3)/12))==0
K=(18+t+4*t*t-3*t**3)/8
second=phiA+phiD-R(7,12)*((1-A)**2+(1-D)**2)+R(1,4)-2*k*A*D/3
assert sp.factor(second-2*A*D*(K-k)/3)==0
assert sp.factor(sp.diff(K,t)-(1-t)*(9*t+1)/8)==0
H=2*A*D*(k-K)/3
T=(3*t**4+3*t**3+19*t*t+39*t+36)/(16*(1+t))
assert sp.factor(sp.diff(H,t)-4*t*(1-t)*(1+t)*(k-T)/(3*(1+t*t)**3))==0
assert sp.factor(sp.diff(T,t)-(9*t**4+18*t**3+28*t*t+38*t+3)/(16*(1+t)**2))==0
assert T.subs(t,0)==R(9,4) and T.subs(t,1)==R(25,8)
assert K.subs(t,R(1,3))==R(7,3)
assert sp.simplify(sp.diff(H,t,2).subs(t,1)-(R(25,8)-k)/3)==0
# O51 exact finite witness: integrate the actual three-piece risk.
q=R(1,10000); S=1-q; kappa=R(19,8); lam=q*(1-kappa*q)/3; B=q/3-q*q/4

def integrated_phi(a,c,b):
    lo,hi=b-c,b
    cuts=[lo]+[r for r in [-a,sp.S(0)] if lo<r<hi]+[hi]
    val=0
    for l,h in zip(cuts,cuts[1:]):
        m=(l+h)/2
        f=R(1,3) if m<=-a else C(a,z) if m<0 else P(a,z)
        val+=sp.integrate(f,(z,l,h))/c
    return val

def row(a,c,b):
    assert 0<b<c
    return S*S*b*b+q*S*(P(a,b)+b**3/(3*c))+q*q*integrated_phi(a,c,b)

A=R(9,10); D=R(1,10); c0=R(3,10)
E=row(A,c0,q*(1-A)/2)+row(D,c0,q*(1-D)/2)+2*lam*A*D
v=sp.symbols('v'); lb=q*S*(1-v)**2/3+q*q*(v*v-3*v+4)/12-q*q*(S*(1-v)+q)**2/(4*S)
coef=sp.Poly(2*lb+2*lam*v*v,v).all_coeffs(); p2,p1,p0=coef
mn=p0-p1*p1/(4*p2)
assert p2>0 and 2*lam>B and E<B<mn
assert B-E==R(116203773657601920019,4665600000000000000000000000000)
assert mn-B==R(8209057037,39494568814800000000)
print('O51: critical profile, derivative signs, exact rational witness verified.')
print('B - trial =',B-E,'; balanced lower bound - B =',mn-B)
# O45: one quadrant singleton at tau=1 and limiting crossover.
p=sp.symbols('p',positive=True)
f=(p-1)**4/(6*(p*p-1))
assert sp.factor(sp.diff(f,p)-((p-1)**2*(p+2)/(3*(p+1)**2)))==0
# elementary triangle integral: a,b>0, L=a+b-1<=min(a,b)
l,u,w=sp.symbols('l u w',positive=True)
assert sp.integrate(sp.integrate((l-u-w)**2,(w,0,l-u)),(u,0,l))==l**4/12
M=sp.simplify(f.subs(p,sp.sqrt(2)))
assert sp.simplify(M-(sp.sqrt(2)-1)**4/6)==0
# exact positive bracket 0.2450 < critical < 0.2451 via rational bounds on sqrt2
lo,hi=R(1414213562373,10**12),R(1414213562374,10**12)
assert lo*lo<2<hi*hi
assert R(2450,10000)**3 < (lo-1)**4/2
assert (hi-1)**4/2 < R(2451,10000)**3
print('O45: quadrant integral, monotonicity, exact critical-scale bracket verified.')
print('critical coefficient:',sp.N((3*M)**R(1,3),16))
