"""Finite nonconstant D on the full ordered chart, including both lost columns.

Variables for the direction calculation follow reflection_finite_d. Reuse only
the definitions and the constant-pivot solver, never the old rank conclusion.
"""
from sympy import symbols, Poly, expand, Rational
from reflection_finite_d import (z,A,k,M,C,D,E,I,J,g,v,w,t,b,d,l,r,m,j,F,h,n,
    o,a,p,V,W,L,T,H,vo,lo,to,uo,U,dh,linear,one,zero,solve_rows)

p2,p1=symbols('p2 p1')
third=Rational(1,3)
root3=[(13,d,3),(12,r,3)]
head=root3+[(11,n,2),(10,m,2),(6,j,1)]
G0=A*M-A*k**2+C*k-D-2*M*k+k**3


def c_pole():
    # c*alpha and c*beta both integral. Keep both columns even if a is zero.
    dy=linear+a*(dh*z*V-uo*L-U*lo)-p*lo+o*vo+p2*z*vo+p1*V
    eq=Poly(dy,z)
    S=solve_rows(dy,one,head+[(9,J,-2),(8,g,-1),(5,w,1),(4,t,1),(3,p2,-2),(2,o,-2)])
    extra=expand(eq.nth(7).xreplace(S))
    assert extra.diff(E)==2*F
    solve_rows(dy,{**zero,h:1},head+[(9,F,-2*third),(8,I,-2*third),
                                      (7,J,-2*third),(4,v,third),(3,w,third),(2,t,third)])
    trivial=solve_rows(dy,{**zero,h:0},head)
    assert all(trivial[i]==0 for i in (d,r,n,m,j))
    # No restriction on R here. The rows 14..7 only use the higher coefficients.
    ss=solve_rows(linear,one,head[:4]+[(9,J,-2),(8,g,-1)])
    assert not expand(dh.xreplace(ss)-5*(2*k-A))
    assert not expand(ss[n]-(3*G0+F+h*k))
    extra=expand(eq.nth(7).xreplace(ss).subs({A:2*k,D:C*k-k**3-2*F/3}))
    assert extra.diff(E)==2*F
    zz=solve_rows(linear,{**zero,h:1},head[:4]+[(9,F,-2*third),(8,I,-2*third),(7,J,-2*third)])
    assert (zz[n],zz[m],zz[r],zz[F],zz[I],zz[J])==(k,M,-2*third,0,0,0)
    print('Constant pole: new pivots with columns p2,p1 and the independent row 7.')


def bounded_D():
    y0,y1,y2,y3,y4,y5=symbols('y0:6')
    p0,p1,p2,p3,p4,p5=symbols('po0:6')
    pe=sum(ci*z**i for i,ci in enumerate((y0,y1,y2,y3,y4,y5)))
    po=sum(ci*z**i for i,ci in enumerate((p0,p1,p2,p3,p4,p5)))
    T2=T+symbols('O')
    dy=T2**2*vo+(2*T2*V+pe)*to+T2*po+o*vo
    for side in [one,zero]:
        sol=solve_rows(dy,side,root3+[(11,p5,1),(10,p4,1),(9,p3,1)])
        N7=expand(((C-A**2)*p5+b*y5+A*p4-p3).xreplace(sol))
        assert not sol[r].has(I,J,T2.coeff(z,0))
        if side==one:
            assert expand(sol[p5]-(6*G0+2*F+2*h*k-2*n))==0
            assert expand(N7-(2*F*M-2*F*h/3-2*F*k**2+2*I*k-2*J-y5))==0
        else:
            assert expand(sol[p5]-2*h*k+2*n)==0 and N7==-2*F*h/3
    print('Bounded D: odd rows 14..9 and the independent pivot on P10.')

def full_columns():
    X,B,chi,Z,ff,gg,jj,mm,u2,u1,al,beta=symbols('X B chi Z ff gg jj mm u2 u1 al beta')
    vv=X**8+A*X**6+B*X**5+C*X**4+chi*X**3+D*X**2+Z*X+E
    mw=X**4+k*X**2+l*X+M
    ll=F*X**6+gg*X**5+I*X**4+jj*X**3+J*X**2+mm*X-M*E
    uu=X**4+(A-k)*X**2+(B-l)*X
    theta=chi-A*l-B*k+2*k*l
    shape=expand(vv-uu*mw-theta*X**3)
    def pi(poly,i):
        q=expand(poly)
        return expand(q.coeff(X,i)-q.coeff(X,8)*vv.coeff(X,i))
    rhs=al*(theta*X**3*vv-uu*ll)-beta*ll+al**2*uu*shape-al**3*uu**2+al*beta*theta*X**3
    rhs+=(vv-al*uu-beta)*(u2*X**2+u1*X)
    assert [pi(rhs,i) for i in (11,10,9,7)]==[expand(v0) for v0 in (
        al*theta,-al*F+u2,al*(A*theta-gg)+u1,
        al*(C*theta-jj-(A-k)*gg-(B-l)*F)+B*u2+A*u1)]
    assert pi(uu**2,6)==A-2*k and pi(uu**2,5)==B-2*l
    assert expand(pi(uu**2,3)-l*pi(uu**2,6)-k*pi(uu**2,5)
                  -2*(A-2*k)*(B-2*l)+theta)==0
    # Finite alpha and c*alpha escaping. Divide the low rows by c*alpha.
    # xi is the coefficient after removing the beta/alpha column.
    xi=-uu*ll+al*uu*shape-al**2*uu**2+(vv-al*uu)*(F*X**2+gg*X)
    omega=symbols('omega')
    sub={B:omega*b,l:omega*l,chi:omega*(A*l+b*k-2*k*l),
         Z:omega*r,gg:omega*h,jj:omega*(k*h+l*F),mm:omega*m}
    xi6,xi5,xi3=[expand(pi(xi,i).subs(sub,simultaneous=True)).coeff(omega,deg)
                     for i,deg in ((6,0),(5,1),(3,1))]
    assert xi6.diff(J)==-1 and xi5.diff(m)==-1
    J0=expand(J+xi6-p*F)
    m0=expand(m+xi5-p*h)
    rem=expand((xi3-p*(k*h+l*F)).subs({J:J0,m:m0},simultaneous=True))
    assert rem.diff(D).subs({b:0,l:0,h:1})==1
    cut={b:0,l:0,h:1,F:0,I:0,J:0,r:-2*third,m:M}
    H0=C-A*k+k**2
    W0=D-(A-2*k)*M-k*H0
    assert expand(xi6.subs(cut)-al*(W0-(A-2*k)*al))==0
    assert expand((xi3-k*xi5).subs(cut)-(W0-5*third*(A-2*k)*al))==0
    print('Both columns, projected cube, bounded-alpha specialization, and W0 formulas.')


if __name__=='__main__':
    full_columns()
    bounded_D()
    c_pole()
