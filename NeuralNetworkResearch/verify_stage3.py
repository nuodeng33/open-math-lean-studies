"""Exact checks of constants in stage 3; not a full proof checker."""
from fractions import Fraction as F
import sympy as s
S,t,z,x,y,eps=s.symbols('S t z x y eps',real=True)
q=1-S; mu=q/2; v=q*(1+3*S)/12

def eq(a,b):
    assert s.simplify(a-b)==0, (a,b)

# Re-derive the earlier O49/O51/O48 static identities.
C=2*S*q*s.integrate(x*x,(x,0,1))+2*q*q*s.integrate(s.integrate(x*(x-y),(y,0,x)),(x,0,1))
D=2*S*q*s.integrate(x*x,(x,0,1))+2*q*q*s.integrate(s.integrate((x-y)**2,(y,0,x)),(x,0,1))
eq(C,2*S*q/3+q*q/4); eq(D,2*v)
L=2*q/3-2*C*t+D*t*t; T=(3+5*S)/(2*(1+3*S))
eq(s.diff(L,t).subs(t,T),0); eq(L.subs(t,1),q*q/3)
eq(L.subs(t,1)-L.subs(t,T),q**3/(24*(1+3*S)))
eq(L.subs({S:F(1,2),t:F(11,10)}),F(13,160)); eq(L.subs({S:F(1,2),t:F(21,20)**2}),F(62401,768000))
Hp=q*v+q*(z-mu)**2/4+S*q*(1-z)**3/3
Hm=q*v+q*(z-mu)**2/4+S*S*z*z+S*q*z**3/3
eq(s.diff(Hp,z).subs(z,F(1,2)),0); eq(v-Hp.subs(z,F(1,2)),q*S*(2+9*S)/48)
eq(s.diff(Hm,z),S*q*z*z+(q/2+2*S*S)*z-q*q/4)
Z=(s.sqrt(10)-3)/2
eq((v.subs(S,F(1,2))-Hm.subs({S:F(1,2),z:Z}))/2,(80*s.sqrt(10)-235)/768)
a=s.Matrix([1,eps]); P=a*a.T/(1+eps**2)
for entry in P*P-P: eq(entry,0)
eq(s.trace(P),1); eq((s.Matrix([mu,mu])-P*s.Matrix([mu,mu]))[0],-mu*eps*(1-eps)/(1+eps**2))
print('PASS earlier static identities (O48/O49/O51)')
# Earlier agenda-extension constants.
assert F(13,192)-F(19,512)==F(47,1536)
g=120; lam=F(1,12*g); t=F(1,2)
assert F(1,4)*(2*t*t)**2/2-t*t/2+3*g*lam*t*t==-F(1,32)
assert F(1,2)*(4*t**3)**2/2-2*t**3+3*g*lam*t*t==-F(1,8)
print('PASS earlier O4/O5/O57 gap constants')
# O45: exact variance on multiactive events and a sufficient recovery region.
eq(4*v-4*q*S**3/3,q*q*(2*S+1)**2/3)
S0=F(999,1000); q0=1-S0; alpha=F(1); eta=F(1,4)
Delta=(1-alpha/2)**3-(1-alpha/(2*(1-eta)))**3
assert Delta==F(19,216) and S0**3*Delta>q0*(2*S0+1)**2
assert 2*(1-eta)**2>1
S1=F(3,4); q1=1-S1; v1=q1*(1+3*S1)/12
assert v1==F(13,192) and q1*q1/3==F(1,48)<q1*S1/3==F(1,16)<v1
assert F(1)>4*v1
print('PASS O45 recovery/transfer constants')
# A5: cyclic convolution energy and sign-character equality.
p,k=s.symbols('p k',positive=True,integer=True)
E=(2*k**3+k)/3-k**4/p
eq(E.subs(k,(p-1)/2),(p*p-1)*(p*p+3)/(48*p))
eq(E.subs(k,(p-1)/2)/(2*p**5),(p*p-1)*(p*p+3)/(96*p**6))
eq((s.sqrt(2)/2)/(4*p),1/(4*s.sqrt(2)*p))
for p0 in [3,5,7,11,19,101]:
    k0=(p0-1)//2; counts=[0]*p0
    for a0 in range(k0):
        for b0 in range(k0): counts[(a0+b0)%p0]+=1
    assert sum(counts)==k0*k0
    assert sum(c*c for c in counts)==(2*k0**3+k0)//3
    assert sum((F(c)-F(k0*k0,p0))**2 for c in counts)==F((p0*p0-1)*(p0*p0+3),48*p0)
print('PASS A5 sharp sign threshold and cyclic lower bound')
# General n-simplex gain for q=1/(4n).
n=s.symbols('n',positive=True,integer=True)
q0=1/(4*n); v0=q0*(4-3*q0)/12
B=(n+1)*q0*q0/(3*n)+(n+1)*(n-1)*q0**3/(4*n)
# coefficient numerator after writing n=2+j, with j>=0
j=s.symbols('j',nonnegative=True)
num=s.fraction(s.factor(v0-B))[0]
poly=s.Poly(num.subs(n,j+2),j)
assert all(c>=0 for c in poly.all_coeffs()) and poly.TC()>0
print('PASS O4 general simplex gap:',s.factor(v0-B))
