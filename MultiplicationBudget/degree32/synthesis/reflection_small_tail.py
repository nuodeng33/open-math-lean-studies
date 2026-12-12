"""Eliminate poles confined to degrees 2,1,0 of the marked divisor."""
from sympy import Poly, symbols, expand

X,A,B,k,l,M,C,chi,D,j,E,F,G,I,H,s,r,c=symbols("X A B k l M C chi D j E F G I H s r c")
V=X**8+A*X**6+B*X**5+C*X**4+chi*X**3+D*X**2+j*X+E
U=X**4+(A-k)*X**2+(B-l)*X
T0=(X**4+k*X**2+l*X+M)*V+F*X**6+G*X**5+I*X**4+H*X**3
T0=expand(T0)
T=sum(T0.coeff(X,i)*X**i for i in range(3,13))
delta=s*X**2+r*X+c
K=expand(delta**2*V-s**2*T)
assert Poly(K,X).degree()==11
for i,f in [(11,2*s*r),(10,r**2+2*s*c-k*s**2),(9,2*r*c+2*A*s*r-l*s**2),
            (7, -s**2*(A*l+B*k)+2*s*r*C+(r**2+2*s*c)*B+2*r*c*A)]:
    assert expand(K.coeff(X,i)-f)==0
assert expand(K.coeff(X,6).subs({r:0,l:0,c:k*s/2})
              -K.coeff(X,8).subs({r:0,l:0,c:k*s/2})*A+s**2*F)==0
def pi(p,i):
    p=expand(p)
    return expand(p.coeff(X,i)-p.coeff(X,8)*V.coeff(X,i))
assert pi(U**2,6)==A-2*k and pi(U**2,5)==B-2*l
assert expand(T**2*V).coeff(X,29)==3*B+2*l
assert expand(expand(T**2*V).coeff(X,25).subs({B:0,l:0,chi:0,G:0}))==3*j
print("Low shifts: leading quadratic equations, F=0, projected cube, and the last odd pivot verified.")
