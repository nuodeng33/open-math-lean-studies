"""Exact high slots and low row coefficients for the G direction.
b=omega, ww=D-Ck+k^3, LL=L2-k*L4, la=lambda, m=P11/omega.
"""
from reflection_free_wide import *
from reflection_ratio import X,V,W,T,L as Lp,I,u,v,w,G4,X4,Z,E,M,alpha,p as pol
from sympy import symbols,factor,expand,Rational as Q
b,y,j,m,n,z,la,ww,LL,y1,y3,y5=symbols('b y j m n z la ww LL y1 y3 y5')
ss={A:2*k,B:b*la/4,l:-3*b*la/8,H:b*k*la/4,G:b,J:b*(k-3*la*F/8+j),Z:b*y,p:b*m,v:b*n,D:ww+C*k-k**3,u:LL+k*I}
def pl(pp):return expand(pp.subs(ss,simultaneous=True))
def ol(pp):return expand(pl(pp)/b)
rhs2=alpha*(h*X**3*V-X4*Lp)+alpha**2*X4*G4-alpha**3*X4**2+(V-alpha*X4)*alpha*(F*X**2+G*X)
S6=pi(expand(rhs2),6)
S5=pi(expand(rhs2),5)
S3=pi(expand(rhs2),3)-k*S5-l*S6
SC=[pl(S6)-F*ol(S5),ol(S3)]
Bs=[expand(rr).coeff(alpha,2) for rr in SC]
As=[expand(rr).coeff(alpha,1) for rr in SC]
Yh=pl(T)**2*pl(V)+pl(T)*(m*b*X**11+pl(A)*m*b*X**9)
ev=Poly(expand(Yh),X)
Y25=expand(ev.nth(25)/b)
ys0=expand(y-Y25/3)
Y23=expand((ev.nth(23)/b).expand().subs(y,ys0))
ns0=expand(n-(ev.nth(21)/b).expand().subs(y,ys0)/2)
N0=expand((ev.nth(19)/b).expand().subs({y:ys0,n:ns0})+C*m)

def high():
    assert Y25.diff(y)==3
    assert not expand(Y23-(m+2*j-la*(F/2+3*ww/4+5*b**2*la**2/256)))
    n0=expand(N0.subs(m,-2*j+la*(F/2+3*ww/4+5*b**2*la**2/256)))
    assert not expand(n0.subs(la,0)+2*F/3)
    assert n0.diff(la).subs({la:0,F:0,ww:0})==LL/4
    assert not expand(Bs[0]-(ww-F*y+15*b**2*la**2/64)).subs(la,0)
    assert expand(Bs[0]-ww+F*y-15*b**2*la**2/64).subs(F,0)==0
    assert not expand(Bs[1]-la*(ww-F+15*b**2*la**2/64))
    core={la:0,b:0,j:0,m:0,F:0,y:-Q(2,3),n:M}
    assert not expand(As[0].subs(core)+LL)
    assert not expand(As[1].subs(core)-ww)
    assert As[1].diff(la).subs(core)==-LL
    assert As[1].diff(F).subs(core)==-Q(2,3)
    kk=symbols('kk')
    sub={**ss,A:2*k+kk}
    kexpr=expand(S3.coeff(alpha,2).subs(sub,simultaneous=True)/b)
    assert kexpr.diff(kk).subs(core)==-Q(5,3)
    assert expand(ol(S5).coeff(alpha,2)).subs(core)==-Q(5,3)
    print('High slots Y25,Y23,Y19 and the free quotient slopes verified.')

def low():
    base={**ss,P[7]:0,P[5]:b*y5,P[3]:b*y3,P[1]:b*y1}
    cut={la:0,j:0,m:0,y:-Q(2,3),n:M,F:0}
    expr=expand((T**2*V+T*pol).subs(base,simultaneous=True).subs(cut))
    ans={y5:2*I/3,y3:2*(LL+k*I)/3}
    for i in (21,19,17,15):
        assert not expand(expr.coeff(X,i).coeff(b,1).subs(ans))
    def coeff(pp,order,odd=True):
        val=expand(pp.coeff(t,order).subs({c:0,s:0,r:0}).subs(base,simultaneous=True))
        return val.coeff(b,int(odd))
    assert not expand(coeff(q7,1).subs(cut).subs(ans)+2*LL/3)
    assert not expand(coeff(q6,2,False).subs(cut)+LL)
    assert not expand(coeff(q3,2).subs({**cut,F:F})-ww+2*F/3)
    assert not expand(coeff(q3,2).diff(la).subs(cut))
    assert not expand(pl(q3.diff(t,r)).subs({**cut,b:0,s:0})+2*LL)
    print('Y21..15, R7/t and R3/t^2 including the linear d term verified.')


def limits():
    from sympy import gcd,resultant
    d,e=symbols('d e')
    # Unit F, or F dominating d,q. Normalize by its own scale.
    p0=2*d**2-4*d/3
    j0=p0+2*d+Q(10,3)
    h0=4*d**2+2*j0-p0+8*d/3
    poly=9*d**4-3*d**3+22*d**2-2*d+10
    assert not expand(p0*j0+2*h0/3-4*poly/9)
    assert Poly(poly,d,modulus=7).is_irreducible
    # d,q,e comparable, q normalized to 1, L=1 by scaling F and D0.
    W=2*d
    lm=3*d+2
    N=-2*F/3+lm/4
    J0=e*N
    P0=2*d*d*F+2*d*N
    K0=lm*F+W
    D0=e+W/e-2*F/3
    M0=J0-P0
    Y=P0+2*J0-3*lm*(D0+2*F/3)/4
    R7=M0-(K0+lm*F-4*d*F+N-2*W/3)
    R3=e*P0-4*d*d*F-(2*J0-P0)+W*(D0-2*F/3-2*d-Q(2,3))
    Q3=(e**3*2/3-e**2*(D0-2*F/3-lm+(K0-M0+lm*F)/2)
        -e*(lm*(D0-F)-5*K0/3+5*M0/3)+2*K0*lm-e*P0-lm*M0)
    def clear(pp):
        a0,b0=factor(pp).as_numer_denom()
        assert len(Poly(b0,e,domain='QQ').terms())==1
        return a0
    A1,A2,A3,A4=map(clear,(Y,R7,R3,Q3))
    results=[resultant(resultant(r0,A1,F),resultant(r0,A2,F),e) for r0 in (A3,A4)]
    assert [Poly(q,d).degree() for q in results]==[26,27]
    assert gcd(*results).is_number
    print('Quartic irreducible modulo 7. Degree 26 and 27 projections coprime.')

def large_d():
    # Coefficients in E_delta - d*E6 after cancellation; set d=1 by weights.
    eps,q,e,R,D0=symbols('eps q e R D0')
    qi,ei,vi,wi=eps**2*q,eps*e,eps*R,eps*D0
    lm=3+2*qi
    x0=-3*qi*LL/4
    kk=-qi*LL/4
    f0=vi-3*qi*LL/4
    M0=vi-qi*LL/12
    hh=qi*LL
    rr=1/(2*qi)
    s0=x0*rr
    E6=kk-lm*f0-ei*(wi+2*f0/3+135*vi/64)-ei**2*(-LL+s0-f0*rr)
    E3=(2*kk*lm-hh-M0*lm-ei*(lm*(wi-f0+135*vi/64)-5*kk/3+5*M0/3)
        -ei**2*(-lm*LL+kk*rr+lm*s0-M0*rr))
    assert not expand(expand(E6).coeff(eps,1)-R*(e**2/(2*q)-3))
    difference=expand(E3-E6)
    assert not difference.coeff(eps,1)
    high_value=LL*e-Q(775,576)*R
    assert not expand(9*e*LL/4-R-3*(3*high_value/4+R/2+45*R/256))
    assert not expand(difference.coeff(eps,2).subs(D0,high_value)+17*LL*q/4
                      -29*LL*e**2/24-17*e*R/36)
    print('Large d: the two remaining ratios would be 136/45 and 19/15.')


if __name__=='__main__':
    high()
    low()
    limits()
    large_d()
