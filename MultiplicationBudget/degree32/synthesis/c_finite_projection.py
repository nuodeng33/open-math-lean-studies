"""C quotient calculation before taking residues. All letters algebraically free."""
import sympy as sp

X=sp.Symbol('X')
A,B,c4,chi,c2,c1,c0=sp.symbols("A B c4 chi c2 c1 c0")
k,l,d=sp.symbols("k l d")
H=sp.symbols("H0:7")
Z,m,n2,n1=sp.symbols("Z m n2 n1")
C=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
L=X**4+k*X**2+l*X
T=C*(L+d)+sum(hi*X**i for i,hi in enumerate(H))
P=X**4+(A-k)*X**2+(B-l)*X+c4-d-k*(A-k)
N=n2*X**2+n1*X
h=chi-A*l-B*k+2*k*l
u,v=2*k-A,2*l-B


def coeff(pp,i):
    return sp.expand(pp).coeff(X,i)


def pi(pp):
    return sp.Matrix([sp.expand(coeff(pp,i)-ci*coeff(pp,8))
                      for i,ci in [(6,A),(5,B),(3,chi)]])


def F(col):
    return sp.expand(col[2]-l*col[0]-k*col[1])


def check():
    R0=T*P-C**2
    J=(coeff(R0,10)*X**2+coeff(R0,9)*X)/2
    R1=sp.expand(R0-2*C*J)
    g=F(pi(T-C*L))
    assert g==H[3]-l*H[6]-k*H[5]
    assert sp.degree(R1,X)==11 and sp.expand(coeff(R1,11)+h)==0
    assert sp.expand(coeff(R1,7)-g-(A**2-c4)*h)==0
    assert not any(coeff(R1,i) for i in (9,10))
    assert pi(T-C*L)==sp.Matrix([H[6],H[5],H[3]])
    assert F(pi(L**2))==-h.expand()
    assert sp.expand(F(pi(P**2))-2*u*v+h)==0
    assert all(not F(pi(L*pp)) for pp in (J,N))
    assert all(not sp.expand(pp) for pp in pi(P**2)[:2,:]+pi(L**2)[:2,:])
    M=T+Z*P/2+m
    Uq=Z*C+m*L+Z*J+N
    Y0=sp.expand(Z*M**2-Uq**2)
    R2=T**2+Z*R1-2*C*N+Z**2*P**2/4+2*m*(T-C*L)
    assert not sp.expand(Y0-Z*(R2+m*Z*P+m**2)+(m*L+Z*J+N)**2)
    high=sp.expand(Y0-Z*T**2)
    assert sp.degree(high,X)==11
    for i,expr in [(11,-Z*h),(10,-2*n2),(9,-2*n1),(7,Z*(g+(A**2-c4)*h)-2*(A*n1+B*n2))]:
        assert not sp.expand(coeff(high,i)-Z*expr)
    t,s=sp.symbols('t s')
    V=pi(T**2-2*C*N)
    F0=pi(R1)
    K=pi(L**2)
    E=pi(P**2)/4+2*s*pi(T-C*L)-2*s*pi(L*(J+t*N))
    E+=t*F0+t**2*V-t*pi((J+t*N)**2)
    lhs=pi(R2-(m*L+Z*J+N)**2/Z).subs({Z:1/t,m:s/t**2})
    assert all(not sp.expand(pp) for pp in t**2*lhs-E+s**2*K/t)
    assert not sp.expand(F(E)-(2*u*v-h)/4-2*s*g-t*(F(F0)-F(pi((J+t*N)**2)))-t**2*F(V))
    print("C exact normalization, triangular high rows, projected vector and transverse scalar verified.")


if __name__=="__main__":
    check()
