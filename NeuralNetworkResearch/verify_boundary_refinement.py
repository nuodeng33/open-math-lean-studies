import sympy as s
R=s.Rational
p,t,k,z,x,a,d,c,b,q,S,v,lam,A=s.symbols('p t k z x a d c b q S v lam A', positive=True)
P=lambda a,z:(a-1)**2/3+(a-1)*z+z*z
C=lambda a,z:P(a,z)+(a+1)*z**3/(3*a*a)
AA=1/(1+t*t); DD=t*t*AA; cc=t*AA
phiA=s.integrate(C(AA,z),(z,-cc,0))/cc
phiD=(s.integrate(C(DD,z),(z,-DD,0))+(cc-DD)/3)/cc
K=(18+t+4*t*t-3*t**3)/8
H=2*AA*DD*(k-K)/3
assert s.factor(phiA+phiD-R(7,12)*((1-AA)**2+(1-DD)**2)+R(1,4)-2*k*AA*DD/3+H)==0
T=(3*t**4+3*t**3+19*t*t+39*t+36)/(16*(1+t))
assert s.factor(s.diff(H,t)-4*t*(1-t)*(1+t)*(k-T)/(3*(1+t*t)**3))==0
assert s.factor(s.diff(T,t)-(9*t**4+18*t**3+28*t**2+38*t+3)/(16*(1+t)**2))==0
assert T.subs(t,0)==R(9,4) and T.subs(t,1)==R(25,8)
print('prior O51 profile: passed')
# re-evaluate finite rational witness from previous checkpoint
qq=R(1,10000); SS=1-qq; kk=R(19,8); ll=qq*(1-kk*qq)/3; B=qq/3-qq*qq/4
def ip(a,c,b):
    lo,hi=b-c,b; cuts=[lo]+[r for r in [-a,s.S(0)] if lo<r<hi]+[hi]
    return sum(s.integrate(R(1,3) if (l+h)/2<=-a else C(a,z) if (l+h)/2<0 else P(a,z),(z,l,h))/c for l,h in zip(cuts,cuts[1:]))
def row(a,c,b):
    return SS*SS*b*b+qq*SS*(P(a,b)+b**3/(3*c))+qq*qq*ip(a,c,b)
E=row(R(9,10),R(3,10),qq/20)+row(R(1,10),R(3,10),9*qq/20)+2*ll*R(9,100)
LB=qq*SS*(1-A)**2/3+qq**2*(A*A-3*A+4)/12-qq**2*(SS*(1-A)+qq)**2/(4*SS)
L=s.Poly(2*LB+2*ll*A*A,A); p2,p1,p0=L.all_coeffs(); mn=p0-p1*p1/(4*p2)
assert p2>0 and 2*ll>B and E<B<mn
assert B-E==R(116203773657601920019,4665600000000000000000000000000)
assert mn-B==R(8209057037,39494568814800000000)
print('prior O51 rational witness: passed',B-E,mn-B)
# O51 new pure boundary: condition on Y=0 and complete square
assert s.expand(S*(b*b+q*(d-1)*b+q*(d-1)**2/3)-S*((q/3-q*q/4)*(1-d)**2+(b-q*(1-d)/2)**2))==0
assert s.expand(s.integrate(x*(d*x+b)**2,(x,0,1))-(d*d/4+2*d*b/3+b*b/2))==0
vv=q/3-q*q/4
assert s.factor((1-q)*vv*(1-d)**2+q*q/3-vv*(1-d)**2-q*q*((2*d-d*d)/3+q*(1-d)**2/4))==0
assert s.expand(v*((1-A)**2+(1-d)**2)+2*lam*c*c-v - (v*((A+d-1)**2+2*(c*c-A*d))-2*(v-lam)*c*c))==0
assert s.simplify(-2*(vv-q*(1-k*q)/3)/q**2+R(2,3)+R(1,3)-(R(3,2)-2*k/3))==0
print('new O51 pure-boundary algebra: passed')
# O45 next order constant
r=s.sqrt(2); eta=((r-1)**4/2)**R(1,3); C0=R(2,3)*(r-1)**3; nu=s.simplify(C0/eta)
assert s.simplify(eta**3/3-(r-1)**4/6)==0
h,e,n=s.symbols('h e n', positive=True)
assert s.series((e*h+n*h*h)**3/(3*h**3),h,0,2).removeO()==e**3/3+e**2*n*h
assert s.simplify(s.diff((r-1+h)**4/6,h).subs(h,0)-C0)==0
J=(p-1)**4/(6*(p*p-1)); assert s.factor(s.diff(J,p)-(p-1)**2*(p+2)/(3*(p+1)**2))==0
# exact rational root bracket for eta and nu (cube nu to remove radicals)
assert s.simplify(nu**3-R(16,27)*(r-1)**5)==0
lo=R(1414213562373,10**12); hi=R(1414213562374,10**12)
assert lo*lo<2<hi*hi
assert R(2450694,10**7)**3<(lo-1)**4/2<(hi-1)**4/2<R(2450695,10**7)**3
assert R(1933270,10**7)**3<R(16,27)*(lo-1)**5<R(16,27)*(hi-1)**5<R(1933271,10**7)**3
print('new O45 second-order constants: passed',eta.evalf(17),nu.evalf(17))
# O45 third coefficient in the crossover Delta=eta*s+nu*s^2+rho*s^3.
w,rho=s.symbols('w rho', real=True)
Delta=e*h+n*h*h+rho*h**3
ax=s.series(Delta**3/(3*h**3),h,0,3).removeO().expand()
di=s.series((w+Delta)**4/6,h,0,3).removeO().expand()
assert s.simplify(ax.coeff(h,2)-(e**2*rho+e*n*n))==0
assert s.simplify(di.coeff(h,2)-(R(2,3)*w**3*n+w*w*e*e))==0
assert s.simplify((ax-di).coeff(h,2).subs(n,R(2,3)*w**3/e)-e*e*(rho-w*w))==0
print('O45 third critical coefficient:',(r-1)**2,((r-1)**2).evalf(17))
