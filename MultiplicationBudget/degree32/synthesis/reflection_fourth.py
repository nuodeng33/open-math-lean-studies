"""The seventh quotient slot controls the cubic displacement for any target."""
from sympy import symbols, expand, Poly

X,A,B,k,l,M,C,H,D,Z,E,F,G,I,J,t,u,s,r,c,alpha = symbols(
    'X A B k l M C H D Z E F G I J t u s r c alpha')
V=X**8+A*X**6+B*X**5+C*X**4+H*X**3+D*X**2+Z*X+E
W=X**4+k*X**2+l*X+M
L=F*X**6+G*X**5+I*X**4+J*X**3
n=u*X**3+s*X**2+r*X+c
delta=t*W+n
P11,P10,P9,P7=symbols('P11 P10 P9 P7')
P=P11*X**11+P10*X**10+P9*X**9+P7*X**7
T=W*V+L
q=sum(coeff*X**i for i,coeff in enumerate(symbols('q0:5')))
Q=T*V+P-delta*V+q
Jstar=expand(Q-(T+delta)*(V-2*t))
assert Poly(Jstar,X).degree()==11
h=H-A*l-B*k+2*k*l
for i,val in [(11,P11-2*u),(10,P10-2*s),(9,P9-2*(r+A*u)),(7,P7-2*(C*u+B*s+A*r))]:
    assert expand(Jstar.coeff(X,i)-val)==0
x=Jstar.coeff(X,11)-alpha*h
y=Jstar.coeff(X,10)+alpha*F
z=Jstar.coeff(X,9)-alpha*(A*h-G)
w=Jstar.coeff(X,7)-alpha*(h*C-J-u-(A-k)*G-(B-l)*F)
N=(C-A**2)*P11+B*P10+A*P9-P7
assert expand(w-(C-A**2)*x-B*y-A*z-(alpha*(u+J-k*G-l*F)-N))==0
print("Universal: alpha*(u+J-kG-lF) = (C-A^2)*P11+B*P10+A*P9-P7.")
