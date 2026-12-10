import sympy as sp
R=sp.Rational
r,x,g,s,t,a,d,c,b,z=sp.symbols('r x g s t a d c b z',positive=True)
q=r**3
P=lambda a,z:(a-1)**2/3+(a-1)*z+z*z
C=lambda a,z:P(a,z)+(a+1)*z**3/(3*a*a)
PL=lambda a,c,b:P(a,b)-(a-1)*c/2-b*c+c*c/3-(a+1)*(c-b)**4/(12*a*a*c)
PS=lambda d,c,b:R(1,3)+(d*(d*d-3*d)/12+((d-1)**2/3-R(1,3))*b+(d-1)*b*b/2+b**3/3)/c
assert sp.factor(PL(a,c,b)-(sp.integrate(P(a,z),(z,b-c,b))+(a+1)/(3*a*a)*sp.integrate(z**3,(z,b-c,0)))/c)==0
assert sp.factor(PS(d,c,b)-((c-b-d)/3+sp.integrate(C(d,z),(z,-d,0))+sp.integrate(P(d,z),(z,0,b)))/c)==0
A=s/(1+t*t);D=A*t*t;C0=A*t
F=sp.factor(PL(A,C0,0)+PS(D,C0,0)-R(7,12)*((1-A)**2+(1-D)**2)-2*g*A*D/3)
assert sp.factor(F.subs(t,0)+R(1,4)+(s-1)**2/4)==0
assert sp.diff(F,s).subs({t:0,s:1})==0
A=A.subs({s:1,t:r*x});D=D.subs({s:1,t:r*x});C0=C0.subs({s:1,t:r*x}); B1=q*(1-A)/2; B2=q*(1-D)/2
assert sp.series(PL(A,C0,B1)-PL(A,C0,0),r,0,5).removeO()==0
assert sp.series(PS(D,C0,B2)-PS(D,C0,0),r,0,5).removeO()==-r**4*x/3
assert sp.series(q*(1-q)*(B1**3+B2**3)/(3*C0),r,0,11).removeO()==0
K=(18+t+4*t*t-3*t**3)/8
Fseg=2*t*t*(K-g)/(3*(1+t*t)**2)
ser=sp.series(Fseg.subs({t:r*x,g:R(9,4)+g*r}),r,0,5).removeO().expand()
assert sp.expand(ser-r**3*(x**3/12-2*g*x*x/3)-r**4*x**4/3)==0
f=R(1,4)+x**3/12-2*g*x*x/3
h=x**4/3-x/3
x0=6**R(1,3);g0=3*x0/16
assert sp.simplify(g0**3-R(81,2048))==0
assert sp.simplify(f.subs({x:x0,g:g0}))==0
assert sp.simplify(sp.diff(f,x).subs({x:x0,g:g0}))==0
assert sp.simplify(sp.diff(f,x,2).subs({x:x0,g:g0})-x0/4)==0
assert sp.simplify(h.subs(x,x0)-5*x0/3)==0
assert sp.simplify(-h.subs(x,x0)/sp.diff(f,g).subs(x,x0)-5/(2*x0))==0
print('O51 exact row integrals, coefficient through r^10, onset derivative PASS')
print('x0=',sp.N(x0,20),'gamma0=',sp.N(g0,20),'gamma1=',sp.N(5/(2*x0),20))
