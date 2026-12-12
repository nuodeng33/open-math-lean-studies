"""Quartic boundary of the original B map. Both inputs and outputs are ordered."""
from sympy import symbols, expand, Poly, factor
from reflection_ratio import (pi, out, lhs, rhs, X, A, B, k, l, M, C, H, D, Z, E,
                              F, G, I, J, t, s, r, c, alpha, u, v, P,
                              h, h11, h10, h9, h6)

K=A-2*k
L=B-2*l
N=C*P[11]-P[7]
R5=pi(out,5)
R3=pi(out,3)
R7=expand(pi(out,7)-A*(h9-A*h11)-B*h10-C*h11)
X6=expand(pi(lhs,6)-pi(rhs,6)-2*t*F)
X5=expand(pi(lhs,5)-pi(rhs,5)-2*t*G)
X3=expand(pi(lhs,3)-pi(rhs,3)-2*t*J+2*t*P[11])
Mix=expand(X3-k*X5-l*X6)
omega,R,Z0,y0,w0=symbols("omega R Z0 y0 w0")


def projection():
    assert expand(Mix.coeff(t)+alpha*h-P[11])==0
    assert expand(Mix.coeff(alpha,3)-2*K*L+h)==0
    assert not Mix.has(c)
    rem0=expand(Mix-t*(P[11]-alpha*h)-alpha**3*(2*K*L-h))
    rem0=expand(rem0.subs({s:alpha*F/2,r:alpha*G/2}))
    assert not rem0.has(t) and Poly(rem0,alpha).degree()<=2
    # Odd coefficient of the alpha^2 error.
    es={A:2*k,B:-2*omega,l:3*omega,H:-2*k*omega,F:0,G:G*omega}
    a2=expand(rem0.coeff(alpha,2).subs(es,simultaneous=True)).coeff(omega,1)
    assert expand(a2-8*(D-C*k+k**3))==0
    assert expand(h11+c*P[11]-2*r*s-k*P[11]*s-t*N)==0
    assert expand(R7.coeff(t,2)-(K*G+L*F-J+k*G+l*F+P[11]))==0
    print("Projection 3-k*5-l*6 and quartic quotient identity verified.")

def residual():
    es={A:2*k,H:-2*k*omega,B:-2*omega,l:3*omega,F:0,G:G*omega,
        r:R*omega*t,J:k*G*omega,P[11]:0,P[7]:P[7]*omega,c:Z0*t}
    def lead(poly,wt,odd=1,sub=es):
        shifted=expand(poly.subs(sub,simultaneous=True))
        assert Poly(shifted,t).degree()<=wt
        return shifted.coeff(t,wt).expand().coeff(omega,odd)
    assert expand(lead(R5,3)+8+3*R)==0
    assert expand(lead(h6-K*t**3,2,0)+3*s-k*I+u)==0
    assert expand(lead(h11,1)-2*R*s+P[7])==0
    assert expand(lead(R3-k*R5-l*h6-h*t**3,2)
                  -G*k**3-2*R*(I*k-u-2*s)-2*R*Z0*(D-C*k))==0
    final=lead(R7-R7.coeff(t,2)*t**2,1,sub={**es,s:0,P[7]:0,P[5]:y0*omega,P[3]:w0*omega})
    assert expand(final-(R+5)*(2*k*P[8]-P[6])-k*y0+w0)==0
    print("Remaining odd high slot contains independent coefficient (R+4)*(2k P8-P6).")

def high_rows():
    z,k,M,C,D,E,J,r,m,a,F,G,v,L,P7,P11=symbols("z k M C D E J r m a F G v L P7 P11")
    V=z**4+2*k*z**3+C*z**2+D*z+E
    W=z**2+k*z+M
    T=W*V+F*z**3+(-E-k*D-M*C)*z**2+J*z-M*E
    dV=-2*L*z**2-2*k*L*z+r
    dT=3*L*V+W*dV+G*z**2+(k*G+3*L*F)*z+m
    dP=P11*(z**5+2*k*z**4)+P7*z**3+sum(h*z**i for i,h in enumerate(symbols("o0:3")))
    P=sum(h*z**i for i,h in enumerate(symbols("P0:5")))
    Y=Poly(T**2*dV+(2*T*V+P)*dT+T*dP,z)
    for vals in [{L:0,G:1},{L:1,F:0,P11:0}]:
        sub=vals.copy()
        u2,u1=symbols("o2 o1")
        for h0,key in [(12,r),(11,P11 if vals[L]==0 else D),(10,m),(9,P7),(8,u2),(7,u1)]:
            row=expand(Y.nth(h0).subs(sub))
            d0=row.diff(key)
            assert d0.is_number and d0
            sub[key]=factor(key-row/d0)
        if vals[L]:
            assert expand(sub[D]-C*k+k**3)==0
            J0=-k*(E+k*sub[D]+M*C)
            assert expand(sub[P7]-2*(J-J0))==0
            assert expand((k*sub[u2]-sub[u1]).subs(J,J0)-symbols("P3")+2*k*symbols("P4"))==0
        else:
            assert sub[P11]==0 and 3*sub[P7]==2*F
    print("Odd top rows, including the secondary G-only chart, verified.")


if __name__=='__main__':
    projection()
    residual()
    high_rows()
