"""Exact algebra for O45 exact critical window and O51 upper endpoint.
Not a verifier of compactness, global exclusion or analytic profiling proofs.
"""
import sympy as sp
R=sp.Rational
# O45: weighted corner integral and exact axis marginal.
q,S,Delta,L,a,b,v,u,x,y=sp.symbols('q S Delta L a b v u x y', positive=True)
# Change variables v'=a*v/L, u'=b*u/L to the unit triangle.
integrand=L**4/(a*b)*(1-x-y)**2*(S+q*L*x/a)*(S+q*L*y/b)
I=sp.integrate(sp.integrate(integrand,(y,0,1-x)),(x,0,1))
k=a*b;p=a+b
expected=S**2*L**4/(12*k)+S*q*p*L**5/(60*k**2)+q**2*L**6/(360*k**2)
assert sp.factor(I-expected)==0
rt=sp.sqrt(2); w=rt-1
D=(1-q)**2*(w+Delta)**4/6+(1-q)*q*rt*(w+Delta)**5/15+q*q*(w+Delta)**6/90
assert sp.simplify(expected.subs({a:rt/2,b:rt/2,S:1-q,L:w+Delta})-D)==0
A=(1-q)*Delta**3/(3*q)+Delta**4/12
assert sp.expand(sp.integrate((1-q*x)*(x-1+Delta)**2,(x,1-Delta,1))/q-A)==0
assert sp.diff(A,Delta)==(1-q)*Delta**2/q+Delta**3/3
# Critical series through fourth coefficient, eliminating eta^3 and nu by exact algebra.
s,e,n,r,f=sp.symbols('s e n r f', positive=True)
del0=e*s+n*s**2+r*s**3+f*s**4
A_series=sp.series(A.subs({q:s**3,Delta:del0}),s,0,4).removeO().expand()
D_series=sp.series(D.subs({q:s**3,Delta:del0}),s,0,4).removeO().expand()
C=2*w**3/3
assert sp.simplify(A_series.coeff(s,3)-(e**2*f+2*e*n*r+n**3/3-e**3/3))==0
assert sp.simplify(D_series.coeff(s,3)-(C*r+2*w**2*e*n+2*w*e**3/3-w**4/3+rt*w**5/15))==0
ca_minus_cd=sp.factor((A_series-D_series).coeff(s,3).subs({f:0,r:w*w,n:C/e}))
ca_minus_cd=sp.simplify(ca_minus_cd.subs(e**3,w**4/2))
assert sp.simplify(ca_minus_cd-(R(25813,810)-R(9128,405)*rt))==0
lo=R(1414213562373,10**12); hi=R(1414213562374,10**12)
assert lo**2<2<hi**2
assert R(9128,405)*lo-R(25813,810)>0
eta=(w**4/2)**R(1,3); nu=C/eta; rho=w*w
sigma=sp.simplify((R(9128,405)*rt-R(25813,810))/eta**2)
print('O45 exact integrals, derivative and fourth critical coefficient: PASS')
print('eta, nu, rho, sigma:',*[sp.N(v,22) for v in (eta,nu,rho,sigma)])
# O51: clipped row integral and correction from saturated lower tail.
a,c,b,z,s,m,kappa=sp.symbols('a c b z s m kappa', real=True)
P=lambda a,z:(a-1)**2/3+(a-1)*z+z*z
Cphi=lambda a,z:P(a,z)+(a+1)*z**3/(3*a*a)
Phi=(a-1)**2/3+(a-1)*(b-c/2)+b*b-b*c+c*c/3-(a+1)*(c-b)**4/(12*a*a*c)
assert sp.simplify(Phi-(sp.integrate(P(a,b-c*y),(y,0,1))+(a+1)/(3*a*a)*sp.integrate((b-c*y)**3,(y,b/c,1))))==0
assert sp.factor(R(1,3)-Cphi(a,-a-z)-z*z/a-(a+1)*z**3/(3*a*a))==0
h=sp.symbols('h',positive=True)
assert sp.simplify(sp.integrate(z*z/a+(a+1)*z**3/(3*a*a),(z,0,h))/c-(h**3/(3*a*c)+(a+1)*h**4/(12*a*a*c)))==0
g=Phi.subs(b,0)-R(7,12)*(1-a)**2
j=(1-a)**2/4+sp.diff(Phi,b).subs(b,0)*(1-a)/2
# For sum of the two rows a=s(1 +/- m)/2, c=s sqrt(1-m^2)/2,
# constant and m^2 coefficients from chain rule.
def pair_coeffs(F):
    base={a:s/2,c:s/2}
    return sp.factor(2*F.subs(base)),sp.factor((s*s/4*sp.diff(F,a,2)-s/2*sp.diff(F,c)).subs(base))
F0,F2=pair_coeffs(g); F0-=kappa*s*s/6; F2+=kappa*s*s/6
J0,J2=pair_coeffs(j)
assert sp.factor(F0+(2*kappa*s*s+3*s*s-11*s+6)/12)==0
assert sp.factor(F2-s*(8*kappa*s-7*s-18)/48)==0
assert sp.factor(J2+(2*s*s-3*s-8)/12)==0
kap=R(25,8)
assert sp.simplify(F2.subs(s,1)-(kappa/6-R(25,48)))==0
Fs0=sp.diff(F0,s).subs({s:1,kappa:kap}); Fs2=sp.diff(F2,s).subs({s:1,kappa:kap})
assert Fs0==-R(5,8) and Fs2==R(3,8) and J2.subs(s,1)==R(3,4)
coef=sp.simplify(J2.subs(s,1)-R(3,2)*Fs0*Fs2)
assert coef==R(141,128)
zeta=sp.symbols('zeta',real=True)
assert sp.solve(coef+zeta/6,zeta)==[-R(423,64)]
# One small-slope saturated tail when m=q*x, b/q->1/4, s->1.
xx=sp.symbols('xx',positive=True)
assert sp.simplify((xx/2-R(1,4))**3/(3*R(1,2)**2)-(xx-R(1,2))**3/6)==0
cc=sp.symbols('cc',real=True)
inner=cc*xx*xx+(xx-R(1,2))**3/6
assert sp.expand(sp.diff(inner,xx)-2*cc*xx-(xx-R(1,2))**2/2)==0
assert sp.simplify(sp.diff((xx-R(1,2))**2/xx,xx)-(1-1/(4*xx**2)))==0
print('O51 clipped-tail formula, profiled curvature and inner scaling: PASS')
print('curvature coefficient =',coef,'; zeta_* =',-6*coef)
