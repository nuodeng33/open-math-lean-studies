"""Mixed large shift at the quartic boundary: exact quotient and scale bounds."""
from sympy import symbols,expand,Poly

X,A,B,k,l,M,C,H,D,Z,E,F,G,I,J,t,s,r,c,alpha,u,v,w=symbols("X A B k l M C H D Z E F G I J t s r c alpha u v w")
V=X**8+A*X**6+B*X**5+C*X**4+H*X**3+D*X**2+Z*X+E
W=X**4+k*X**2+l*X+M
L=F*X**6+G*X**5+I*X**4+J*X**3+u*X**2+v*X+w
n=s*X**2+r*X+c
delta=t*W+n
P=list(symbols('p0:12'))
T=W*V+L
P[10]=0
P[9]=A*P[11]
p=sum(co*X**i for i,co in enumerate(P))
Q=Poly(W*p,X).div(Poly(T,X))[0].as_expr()
U=W*p-T*Q
out=expand(-t*U-n*p+(t*Q-s**2)*delta+n**2*V-s**2*T-t*(2*n+t*W)*(L+delta)+(s*X+r)*P[11]*(T+delta))
assert Poly(out,X).degree()<=11
corr=t**2*W+2*t*n+s**2-t*Q-(s*X+r)*P[11]
assert expand(out-(-delta*p+delta**2*V-corr*(T+delta)))==0
def pi(poly,i):
    return expand(poly.coeff(X,i)-poly.coeff(X,8)*V.coeff(X,i))

h11,h10,h9,h6=(pi(out,i) for i in (11,10,9,6))
err=(h11-2*r*s+c*P[11],
     h10-2*c*s+F*t**2+k*s**2-r**2,
     h9-A*h11-2*c*r+G*t**2+l*s**2)
for h in err:
    assert Poly(expand(h),s,r,t,c).total_degree()<=1 and not expand(h).has(c)
for mon in Poly(h6-t**3*(A-2*k),t,s,r,c).as_dict():
    assert sum(mon)<=2 or mon in ((2,1,0,0),(1,0,0,1))
assert expand((h6-t**3*(A-2*k)).coeff(t,1).coeff(c,1))==-2*F
print("R11,R10,R9-A R11, and R6 retain only the stated high terms.")

# Terms in the two low projections that multiply beta have been
# separated out. Changes to V's constant do not affect pi_6 or pi_5.
X4=X**4+(A-k)*X**2+(B-l)*X
h=H-A*l-B*k+2*k*l
G4=V-X4*W-h*X**3
lhs=expand(p-2*n*V+2*t*L+2*t*delta+corr)
rhs=expand(alpha*(h*X**3*(V-2*t)-X4*(L+3*t*W+n))
           +alpha**2*X4*(G4-2*t)-alpha**3*X4**2)
for i,component,K in ((6,F,A-2*k),(5,G,B-2*l)):
    rem=expand(pi(lhs,i)-pi(rhs,i)-2*t*component-alpha**3*K)
    assert not rem.has(c,t)
    assert Poly(rem,alpha,s,r).total_degree()<=2
print("The two projected low equations have errors of degree at most two; no t or c remains.")
