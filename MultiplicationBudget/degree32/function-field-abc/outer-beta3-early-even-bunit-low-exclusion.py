"""Direct monic-division certificate, no q/t row or pivot."""
from sympy import Poly, symbols, expand
x,b,a,l,i,h,k,j,u,v,U=symbols('x b a l i h k j u v U')
def X(s):return Poly(s,x)
D=X(x**12+b)
Q0,R0=divmod(X(x**32),D)
E=X(a*x**10+l*x**6+i*x**2)
H=X(h*x**9+k*x**5+j*x)
T=X(u*x**7+v*x**3)
Q2,R2=divmod(-E*Q0,D)
Q1,R1=divmod(X(U*x**29)-H*Q0,D)
R3=(-H*Q2-E*Q1-T*Q0).rem(D)
assert expand(R2.nth(10)-2*b*i)==0
assert expand((-X(v*x**3)*Q0).rem(D).nth(11)-2*b*v)==0
assert (-X(u*x**7)*Q0).rem(D).nth(11)==0
c3=-2*u+6*a*h-2*a*U
L3=expand(R3.nth(3)-c3*R0.nth(8))
assert expand(L3+4*b*(j*l+i*k))==0
assert expand(R3.nth(7)+4*j*a*b-2*U*b*i+4*b*h*i+6*b*k*l)==0
from sympy import Matrix
G=Matrix([R2.nth(10),L3,R3.nth(7)]).jacobian((i,l,a))
assert expand(G.det()-32*b**3*j**2)==0
print('258: original low rows exclude the p=r=0,b-unit early-even support for every q,t rate.')
