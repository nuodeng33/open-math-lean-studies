import sympy as sp
R=sp.Rational
q,s,t,k,g,x,a,d,c,b,z=sp.symbols('q s t k g x a d c b z', positive=True)
P=lambda a,z:(a-1)**2/3+(a-1)*z+z*z
C=lambda a,z:P(a,z)+(a+1)*z**3/(3*a*a)
assert sp.factor(sp.integrate(C(a,z),(z,-a,0))/a-(a*a-3*a+4)/12)==0
A=s/(1+t*t); D=s*t*t/(1+t*t); C0=s*t/(1+t*t)
pa=(A-1)**2/3-(A-1)*C0/2+C0*C0/3-(A+1)*C0**3/(12*A*A)
pd=R(1,3)+t*D*(D-3)/12
assert sp.factor(sp.integrate(C(A,z),(z,-C0,0))/C0-pa)==0
assert sp.factor((sp.integrate(C(D,z),(z,-D,0))+(C0-D)/3)/C0-pd)==0
F=sp.factor(pa+pd-R(7,12)*((1-A)**2+(1-D)**2)-2*k*A*D/3)
K=(18+t+4*t*t-3*t**3)/8
assert sp.factor(F.subs(s,1)+R(1,4)-2*t*t*(K-k)/(3*(1+t*t)**2))==0
assert sp.factor(F.subs(t,0)+R(1,4)+(s-1)**2/4)==0
assert sp.diff(F,s).subs({t:0,s:1})==0
S=1-q
assert sp.expand(q*S*(a-1)**2/3-S*q*q*(a-1)**2/4-(q*(a-1)**2/3-R(7,12)*q*q*(a-1)**2+q**3*(a-1)**2/4))==0
r=sp.symbols('r',positive=True)
inner=sp.factor(sp.limit((2*t*t*(K-k)/(3*(1+t*t)**2)).subs({t:r*x,k:R(9,4)+g*r})/r**3,r,0))+R(1,4)
assert sp.expand(inner-(x**3/12-2*g*x*x/3+R(1,4)))==0
assert sp.diff(inner,x).subs(x,16*g/3)==0
assert sp.expand(inner.subs(x,16*g/3)-(R(1,4)-R(512,81)*g**3))==0
gamma=(R(81,2048))**R(1,3)
print('O51 lower layer identities PASS; gamma_* =',sp.N(gamma,18),'lambda shift',sp.N(gamma/3,18))
# O45 two direction allocation: exact piecewise coding gains can be integrated for a rational-angle trial.
# At tau=1 use unit u=(3/5,4/5), v=(4/5,3/5).
# disjoint positive region of trial directions can already beat the single diagonal? use exact polygon integration below.
from fractions import Fraction as Fr
from math import factorial
Fq=Fr
# Polynomial integration over a triangle by affine substitution into the unit simplex.
u=(Fq(4,5),Fq(3,5)); v=(Fq(3,5),Fq(4,5))
dot=lambda a,b:sum(i*j for i,j in zip(a,b))
rho=dot(u,v)
X,Y,U,V=sp.symbols('X Y U V')
# Cut a convex polygon by A*x+B*y+C>=0 using exact rational arithmetic.
def cut(poly,A,B,C):
    out=[]
    for p1,p2 in zip(poly,poly[1:]+poly[:1]):
        f=A*p1[0]+B*p1[1]+C; g=A*p2[0]+B*p2[1]+C
        if f>=0: out.append(p1)
        if (f>0 and g<0) or (f<0 and g>0):
            t0=f/(f-g); out.append(tuple(p1[i]+t0*(p2[i]-p1[i]) for i in range(2)))
    return out
sq=[(Fq(0),Fq(0)),(Fq(1),Fq(0)),(Fq(1),Fq(1)),(Fq(0),Fq(1))]
def integrate_poly(poly,f):
    val=sp.S(0)
    for i in range(1,len(poly)-1):
        p0,p1,p2=poly[0],poly[i],poly[i+1]
        ax=p1[0]-p0[0]; bx=p2[0]-p0[0]; ay=p1[1]-p0[1]; by=p2[1]-p0[1]
        det=abs(ax*by-bx*ay)
        P=sp.Poly(f.subs({X:p0[0]+ax*U+bx*V,Y:p0[1]+ay*U+by*V},simultaneous=True),U,V)
        val+=det*sum(coeff*R(factorial(i)*factorial(j),factorial(i+j+2)) for (i,j),coeff in P.terms())
    return sp.factor(val)
# single u active: u.h-1>=0 and (v-rho*u).h+(rho-1)<=0
p=dot(u,(X,Y))-1; r=dot(v,(X,Y))-1
single=cut(cut(sq,*u,Fq(-1)),rho*u[0]-v[0],rho*u[1]-v[1],1-rho)
# both active: p-rho*r>=0, r-rho*p>=0
both=cut(cut(sq,u[0]-rho*v[0],u[1]-rho*v[1],rho-1),v[0]-rho*u[0],v[1]-rho*u[1],rho-1)
J=2*integrate_poly(single,p*p)+integrate_poly(both,(p*p-2*rho*p*r+r*r)/(1-rho*rho))
assert J==R(110,21609)
M=(sp.sqrt(2)-1)**4/6
print('O45 two-atom trial integral:',J,'M=',sp.N(M,14),'gain increment=',sp.N(J-M,14))
# The exact trial may or may not beat M; certify the sign by rational root bounds.
lo=R(1414213562373,10**12);hi=R(1414213562374,10**12)
assert lo**2<2<hi**2
assert J>(hi-1)**4/6
print('trial strictly beats single diagonal: PASS')
