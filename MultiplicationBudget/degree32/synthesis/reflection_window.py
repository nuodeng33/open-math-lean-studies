"""Bounded alpha and finite c/t^2 at the quartic pole."""
from sympy import Poly, expand, symbols, Rational

def identity():
    Y,T,M,V,L,P,Q,Z,R,t,c=symbols("Y T M V L P Q Z R t c")
    delta=t*M+c
    D=T+delta
    actual=R-delta*P+delta**2*V-(t**2*M+2*t*c-t*Q)*D
    rhs=R-t*Z+t**2*M*(Q-L)-t**3*M**2+c*(-P+t*(Q-2*L))+c**2*V-3*t**2*c*M-2*t*c**2
    assert expand((actual-rhs).subs({Z:M*P-Q*T,T:M*V+L},simultaneous=False).subs(T,M*V+L))==0
    print("Projected quartic shift with the full quotient correction.")


def pivots():
    z,k,M,C,D,E,J,r,m,a=symbols("z k M C D E J r m a")
    V=z**4+2*k*z**3+C*z**2+D*z+E
    W=z**2+k*z+M
    T=W*V+(-E-k*D-M*C)*z**2+J*z-M*E
    assert expand(T).coeff(z,2)==expand(T).coeff(z,0)==0
    dV=-2*z**2-2*k*z+r
    dT=3*V+W*dV-Rational(5,2)*a*(z**2+k*z)+m
    dP=Rational(5,2)*a**2*(z**4+2*k*z**3)
    P=sum(h*z**i for i,h in enumerate(symbols("P0:5")))
    Y=Poly(T**2*dV+(2*T*V+P)*dT+T*dP,z)
    subs={}
    for i,X,pivot in [(12,r,3),(11,D,6),(10,m,2),(9,J,-2)]:
        row=expand(Y.nth(i).subs(subs))
        assert row.diff(X)==pivot and not row.has(*symbols('P0:5'))
        subs[X]=expand(X-row/pivot)
    print("Simple pivots in the exceptional K=0, odd L nonzero direction.")

if __name__=='__main__':
    identity()
    pivots()
