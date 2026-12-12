"""Exact coefficient pivots on the reflection pencil with finite nonconstant D."""
from sympy import Poly,symbols,expand,Rational
z,A,k,M,C,D,E,I,J,g,v,w,t,b,d,l,r,m,j,F,h,n,u,o,a,p=symbols("z A k M C D E I J g v w t b d l r m j F h n u o a p")
V=z**4+A*z**3+C*z**2+D*z+E
W=z**2+k*z+M
L=F*z**3+I*z**2+J*z-M*E
T=W*V+L
H=g*V+v*z**2+w*z+t
vo=b*z**2+d*z+r
lo=h*z**2+n*z+m
to=l*V+W*vo+lo
ho=g*vo+j
U=z**2+(A-k)*z
uo=b-l

dh=d-A*l-b*k+2*k*l
linear=T**2*vo+(2*T*V+H)*to+T*ho
zero={b:0,l:0}
one={b:-2,l:3}


def solve_rows(poly,fixed,pivots):
    R=Poly(poly,z)
    S=dict(fixed)
    for i,X,c in pivots:
        val=expand(R.nth(i).xreplace(S))
        assert val.diff(X)==c,(i,X,val.diff(X))
        S[X]=expand(X-val/c)
        for sym in S:
            if sym != X and hasattr(S[sym],'xreplace'):
                S[sym]=S[sym].xreplace({X:S[X]})
    return S


def finite_scaled():
    dy=linear+a*(dh*z*V-uo*L-U*lo)-p*lo+o*vo
    head=[(13,d,3),(12,r,3),(11,n,2),(10,m,2),(6,j,1)]
    S=solve_rows(dy,one,head+[(9,J,-2),(8,g,-1),(5,w,1),(4,t,1),(2,o,-2)])
    assert expand(dh.xreplace(S))==-5*A+10*k
    q=Rational(1,3)
    solve_rows(dy,{**zero,h:1},head+[(9,F,-2*q),(8,I,-2*q),(7,J,-2*q),(4,v,q)])
    S=solve_rows(dy,{**zero,h:0},head)
    assert all(S[x]==0 for x in (d,r,n,m,j))
    print("Finite rescaled parameters: rank-drop dimensions at most 15.")


def pole_scaled():
    high=linear.xreplace({F:0,h:0,n:0})
    pivot=[(13,d,3),(12,r,3),(10,m,2),(6,j,1)]
    solve_rows(high,one,pivot+[(11,D,6),(9,J,-2),(8,g,-1)])
    S=solve_rows(high,zero,pivot)
    assert all(S[x]==0 for x in (d,r,m,j))
    print("Pole of a rescaled parameter: three independent even restrictions.")


def bounded_constant():
    O,G0,G1,G2,G3,G4,H0,H1,H2=symbols("O G0:5 H0:3")
    TT=T.xreplace({F:0})+O
    hpar=H0+H1*z+H2*z**2+a*dh*((C-a)*z**3+A*z**4+z**5)
    tpar=to.xreplace({h:0,n:a*dh})
    gpar=G0+G1*z+G2*z**2+G3*z**3+G4*z**4
    RR=TT**2*vo+(2*TT*V+gpar)*tpar+TT*hpar
    S=solve_rows(RR,one,[(13,d,3),(12,r,3),(11,D,6),(10,m,2),(9,J,-2)])
    assert all(not S[x].has(G0,G1) for x in (d,r,D,m,J))
    assert expand(tpar.xreplace(S)).coeff(z,4)==1
    S=solve_rows(RR,zero,[(13,d,3),(12,r,3)])
    assert S[d]==S[r]==0
    print("Only beta escapes: rows 11,10,9 are triangular; J0,J1 remain free.")


def division():
    X,B,chi,al,be,L6,L5,L4,L3,L2,L1,L0,V4,V2,V1,V0=symbols(
        "X B chi al be L6 L5 L4 L3 L2 L1 L0 V4 V2 V1 V0")
    vv=X**8+A*X**6+B*X**5+V4*X**4+chi*X**3+V2*X**2+V1*X+V0
    mm=X**4+k*X**2+l*X+M
    ll=L6*X**6+L5*X**5+L4*X**4+L3*X**3+L2*X**2+L1*X+L0
    uu=X**4+(A-k)*X**2+(B-l)*X
    hh=chi-A*l-B*k+2*k*l
    gg=expand(vv-uu*mm-hh*X**3)
    assert set(Poly(gg,X).as_dict())=={(0,),(1,),(2,),(4,)}
    cc=vv-al*uu-be
    tt=mm*vv+ll
    shift=-al*gg+2*al**2*uu+be*mm
    actual=expand(cc*tt+al*cc**2+cc*shift-tt*vv)
    expected=expand(al*(hh*X**3*vv-uu*ll)-be*ll+al**2*uu*gg-al**3*uu**2+al*be*hh*X**3)
    def proj(f):
        fp=expand(f-f.coeff(X,8)*vv)
        return [fp.coeff(X,i) for i in (11,10,9,7,6,5,3)]
    assert proj(actual)==proj(expected) and Poly(actual,X).degree()<=11
    assert proj(actual)[:4]==[expand(q) for q in (
        al*hh,-al*L6,al*(hh*A-L5),al*(hh*V4-L3-(A-k)*L5-(B-l)*L6))]
    print("Exact double division and all seven projected rows over QQ.")


if __name__=='__main__':
    division()
    finite_scaled()
    pole_scaled()
    bounded_constant()
