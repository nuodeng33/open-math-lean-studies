"""C chart with only the constant term of the octic unbounded."""
import sympy as sp

from c_finite_projection import X,A,B,c4,c0,C,H,T,L,P,u,v,h,N,k,l,Z,m,d,coeff,pi,F

D=C.subs(c0,0)
L0=L+d
T0=T.subs(c0,0)
c=sp.Symbol("c")
HH=T0-D*L0
p=H[3]+(k-A)*H[5]+(l-B)*H[6]
g=H[3]-l*H[6]-k*H[5]
J=(coeff(T0*P-D**2,10)*X**2+coeff(T0*P-D**2,9)*X)/2
H1=H[6]*X**2+H[5]*X
r=sp.symbols("r0:12")
i=sp.symbols("i0:8")
R=sum(y*X**j for j,y in enumerate(r))
I=sum(y*X**j for j,y in enumerate(i))
def split(poly):
    pol=sp.Poly(sp.expand(poly),X,domain="EX")
    b=sp.Poly(D,X,domain="EX")
    out=pol.div(b)
    return tuple(pp.as_expr().expand() for pp in out)

G0,J0=split(HH**2+R)
G1,J1=split(L0*HH)
M=T0-c*L0/2+Z*P/2+m
Uq=Z*D+m*L0+Z*J+N+c*H1/2
Q=T0**2+R-c*((D-c)*L0**2+c**2+2*L0*HH+G0-2*c*G1)
Ic=I-c*(c**2*(L0**2-D-c)-2*c*(J1-c*G1)+J0-c*G0)
def check():
    Y=D*(T0**2+R)+I
    assert not sp.expand(Y-(D+c)*Q-Ic)
    assert sp.degree(Ic,X)<8
    assert sp.expand(coeff(J1,7)-p)==0 and not sp.expand(p-g-u*H[5]-v*H[6])
    assert not sp.expand(coeff(Ic,7)-i[7]+c*coeff(J0,7)-2*c**2*p)
    at={H[6]:0,H[5]:0,H[3]:0,r[11]:0}
    assert not sp.expand(coeff(J0,7).subs(at)-r[7]+A*r[9]+B*r[10])
    assert not sp.expand(2*p-2*g-2*(u*H[5]+v*H[6]))
    c2,c1=sp.symbols('b2 b1')
    assert not sp.expand(F(pi((m*L0+c2*X**2+c1*X)**2))+h*m**2-2*c2*c1)
    y30,y29,y27=[coeff(D*T0**2,j) for j in [30,29,27]]
    assert not sp.expand(y30*y29/4-2*(y27-y30*y29/2)/3-5*u*v/4+2*h)
    assert not any(sp.expand(pp) for pp in pi(Ic).diff(c,3)+6*pi(L0**2))
    err=sp.expand(Z*(M**2-Q)-Uq**2)
    assert sp.degree(err,X)<=11
    for j,expr in [(11,-Z*h-r[11]),(10,-2*N.coeff(X,2)-r[10]),(9,-2*N.coeff(X,1)-r[9]),(7,Z*(g+(A**2-c4)*h)+c*p-2*(A*N.coeff(X,1)+B*N.coeff(X,2))-r[7])]:
        assert not sp.expand(coeff(err,j)-Z*expr)
    expected=Z*(T0*P-D**2-2*D*J)-2*D*N-R+c*(L0*HH-D*H1+G0)
    expected+=(Z*P-c*L0)**2/4-c**2*L0**2+2*m*(T0-D*L0)
    assert not any(sp.expand(pp) for pp in pi(err-Z*expected+(m*L0+Z*J+N+c*H1/2)**2))
    assert F(pi(L0*P))==-h.expand()
    print("C constant: exact quotient, remainder, high rows and three low projections checked.")


if __name__=="__main__":
    check()
