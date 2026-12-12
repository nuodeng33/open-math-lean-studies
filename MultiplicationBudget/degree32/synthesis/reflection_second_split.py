"""The G-only chart at the original quartic pole. Exact error ideals and residues."""
from sympy import expand, symbols, Poly
from reflection_first_split import (A,B,k,l,M,C,H,D,Z,F,G,I,J,t,s,r,c,alpha,u,v,P,h,
    h11,h10,h9,h6,omega,R5,R3,R7,X6,X5)

d,e,z,bs,ls,hs,KK,Y,T,Z1,V1,u1,u3,u5=symbols("d e z bs ls hs KK Y T Z1 V1 u1 u3 u5")
b0,w0,a0,q0=symbols("b0 w0 a0 q0")
L=bs-2*ls
base={A:2*k+KK,B:omega*bs,l:omega*ls,H:omega*hs,G:omega,
      J:omega*(k+F*ls+e*T),r:omega/(2*e),s:F/(2*e),
      t:1/(d*e),c:z/(d**2*e),P[11]:omega*Y,P[7]:omega*(C*Y-T),
      P[5]:omega*u5,P[3]:omega*u3,P[1]:omega*u1,v:omega*V1,Z:omega*Z1,
      alpha:1/e}


def norm(expr):
    return expand(expr.subs(base,simultaneous=True))


def integral(expr):
    # All named parameters and d,e,omega are integral, apart from explicit
    # inverse powers that must cancel in each claimed error.
    Poly(expand(expr),d,e,omega,domain='EX')


def primary():
    R9=norm((h9-A*h11)/(omega*t**2))
    N5=norm(R5/(omega*t**3))
    N6=norm(h6/t**3)
    N7=norm(R7/(omega*t**2))
    integral((R9-z+1-(d**2)*(-ls*F**2/4))/(d*e))
    integral((N5-L+3*d/2+2*e*z)/(d*e))
    integral((N6-KK+(3*d/2+2*e*z)*F)/(d*e))
    integral((N7-KK-F*L-Y-e*(z-1)*T+2*d*F)/(d*e))
    assert not expand(norm(h11/(omega*t))-d*F/(2*e)+z*Y/d-T-k*Y*d*F/2)
    residual10=norm(h10/t)-F*(z-1)/(d*e)-d*(omega**2-k*F**2)/(4*e)
    residual10=expand(residual10)
    integral(residual10)
    assert not expand(residual10.subs({omega:0,d:0,KK:0})-2*k*P[8]+P[6])
    # Difference of two quotient rows, with the common beta eliminated.
    W=D-C*k+k**3
    err=expand(norm(e**2*(X6-F*X5/omega))-(KK-F*L)/e)
    integral(err)
    assert not expand((err+W).subs({KK:0,F:0,e:0,omega:0}))
    assert not expand((err+W).subs({KK:0,F:0,e:0,bs:0,ls:0}))
    print("Exact errors after scaling: R9, R5, R6, R7, R11, R10 and beta elimination.")

def secondary():
    val={e:d*b0,F:2*d*b0*s,KK:d**2*b0*q0,z:1+d**2*a0,Y:d**2*b0*Y,
         T:d*T,D:C*k-k**3+d*w0,bs:d*bs,ls:d*ls,hs:d*(k*bs+d*hs)}
    def check(expr):
        val0=expand(norm(expr).subs(val,simultaneous=True))
        Poly(val0,d,b0,omega,domain='EX')
        return expand(val0.subs({d:0,b0:0,omega:0}))
    assert not expand(check((h6-F*R5/omega)/t**2)-q0+2*L*s-I*k+u)
    assert not expand(check((R3-k*R5-l*h6-h*t**3)/(d*t**2*omega))-w0-I*k+u+2*s)
    assert not expand(check(h11/(d*omega*t))-s-T)
    print("Deep chart: W/d = U, then s = 0.")


def tangent():
    # Only the part constant and linear in the secondary scale survives.
    z0,b1,b2=symbols("z0 b1 b2")
    l0=-L/8
    E=symbols('E')
    W=z0**2+k*z0+M
    V=z0**4+2*k*z0**3+C*z0**2+(C*k-k**3)*z0+E
    Ic=-E-k*(C*k-k**3)-M*C
    T0=expand(W*V+Ic*z0**2+u*z0-M*E)
    dotV=-2*l0*z0**2-2*k*l0*z0+b1
    dotT=3*l0*V+W*dotV+z0**2+k*z0+b2
    P7=symbols('P7')
    jet=Poly(expand(T0**2*dotV+2*T0*V*dotT+T0*P7*z0**3),z0)
    sub={}
    for power,key in [(12,b1),(10,b2),(9,P7)]:
        expr=expand(jet.nth(power).subs(sub))
        a=expr.diff(key)
        assert a.is_number and a
        sub[key]=expand(key-expr/a)
    assert not expand(sub[P7]+L*(u-Ic*k)/4)
    print("Odd prefix gives T/d = (lambda/d)*U/4.")


if __name__=="__main__":
    primary()
    secondary()
    tangent()
