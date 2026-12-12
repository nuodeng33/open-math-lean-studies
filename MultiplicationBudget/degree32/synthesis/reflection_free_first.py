"""First remaining odd direction: the free s,r give two incompatible limits.
b is omega, m is P11/omega, j is J0/omega, z=c/t. X is the polynomial variable.
"""
from reflection_free_wide import (A,B,C,D,H,F,G,J,k,l,r,s,t,c,h,h10,h9,P,p,n7,q6,q7,q3,pi,Poly)
from reflection_ratio import X,V,W,T,L as Lp,I,u,v,w,G4,X4,Z,E,M
from sympy import symbols,factor,expand,Rational as Q
b,g,y,j,m,n,z=symbols('b g y j m n z')
sub={A:2*k,B:-2*b,l:3*b,H:-2*k*b,G:g*b,J:b*(k*g+3*F+j),Z:b*y,p:b*m,v:b*n}
def plug(pp):return expand(pp.subs(sub,simultaneous=True))
def od(pp):return expand(plug(pp)/b)
def zero(pp):return expand(pp).subs({b:0,j:0,m:0,F:0,D:C*k-k**3})
Y=plug(T)**2*plug(V)+plug(T)*(m*b*X**11+2*k*m*b*X**9)
eq25=expand(expand(Y).coeff(X,25)/b)
ys=expand(y-eq25/3)
eq23=expand(expand(Y).coeff(X,23).subs(y,ys)/b)
ds=expand(D-eq23/eq23.diff(D))
from reflection_ratio import alpha
rhs2=alpha*(h*X**3*V-X4*Lp)+alpha**2*X4*G4-alpha**3*X4**2+(V-alpha*X4)*alpha*(F*X**2+G*X)
def cols(pp):
 e0=pi(expand(pp),6)
 e1=pi(expand(pp),5)
 e2=expand(pi(expand(pp),3)-k*e1-l*e0)
 return [plug(e0),od(e1),od(e2)]
cc=cols(rhs2)

z0=Q(-8,3)
high={**sub,P[7]:-2*b*(I*k-u),P[5]:b*symbols('y5'),P[3]:b*symbols('y3'),P[1]:b*symbols('y1')}
def residual(pp):return expand(expand(pp.subs(high,simultaneous=True))/b)
base={F:0,m:0,j:0,b:0,D:C*k-k**3,y:ys.subs({F:0}),s:Q(-3,8)*(u-I*k),z:g/(2*z0)}
def disp(pp):return factor(pp.subs(base,simultaneous=True))
def cut(pp):
 return expand(residual(pp).subs({c:t*z,r:t*b*z0})).coeff(t,1)


def projections():
    L0=u-I*k
    assert eq25.diff(y)==3 and eq23.diff(D)!=0
    assert not expand(ds-(C*k-k**3-2*F/3-5*b**2/3-j/3-m/6))
    xi=(-10*F+80*b**2-2*j-m)/6
    for i,val,mult in [(0,-L0,1),(2,8*L0,-8)]:
        assert not expand(zero(cc[i].coeff(alpha,1).subs(y,ys))-val)
        assert not expand(cc[i].coeff(alpha,2).subs({y:ys,D:ds})-mult*xi)
    assert not expand(disp(residual(n7))+2*L0)
    for row,v0 in [(q6,-3*s-L0),(q3,-4*z0*s-2*z0*L0)]:
        poly=plug(row) if row==q6 else od(row)
        got=expand(poly.subs({c:t*z,r:t*b*z0})).coeff(t,2)
        assert not expand(zero(got)-v0)
    assert not expand(disp(cut(h10*b))-(Q(9,64)*g*L0-P[6]+2*k*P[8]))
    print('Exact Y25,Y23, quotient columns and the t^2 coefficients at D=Ck-k^3.')


def last_seventh():
    from reflection_ratio import p as polynomial
    y5,y3=symbols('y5 y3')
    vv,tt=plug(V),plug(T)
    proj=polynomial.subs(high,simultaneous=True)
    actual=Poly(expand(tt**2*vv+tt*proj),X)
    ans={}
    for i,unknown,slope in [(21,n,2),(17,y5,1),(15,y3,1)]:
        eq=expand((actual.nth(i)/b).expand().subs(base,simultaneous=True).subs(ans))
        assert eq.diff(unknown)==slope
        ans[unknown]=expand(unknown-eq/slope)
    assert not expand(disp(expand(actual.nth(19)/b)).subs(ans))
    assert not expand(disp(cut(q7)).subs(ans)-11*g*(u-I*k)/24+4*(P[6]-2*k*P[8])/3)
    assert Q(11,24)-Q(1,8)==Q(1,3)
    print('Y21, Y19, Y17, Y15 and the free seventh remainder at order t verified.')


def constants():
    # Divide by the nonzero L. No division by g in either case.
    for T0 in (Q(3),Q(2,3)):
        K0,H0=Q(-1,8),Q(-4,3)
        m0,j1=H0/T0,Q(-2)
        f1=(j1-m0)/z0
        v1=f1/z0**2
        xi=(-10*f1+80*v1-2*j1-m0)/6
        first=-K0/T0+xi+1/z0-1
        delta=(H0+8*K0)/T0+z0*K0
        if T0==3:
            assert (f1,v1)==(Q(7,12),Q(21,256))
            assert first==Q(-407,864) and delta==Q(-4,9)
            assert (z0+8)*first!=delta
        else:
            assert (f1,v1)==(0,0)
            assert T0*first==-Q(1,8) and T0*delta==-Q(19,9)
            assert T0*z0+8==Q(56,9)
    print('Incompatible leading systems at t/alpha^2 = 3 and 2/3.')


if __name__=='__main__':
    projections()
    last_seventh()
    constants()
