"""Rule out a leading quintic by comparison of eight exact initial equations."""
from sympy import Matrix, Poly, Rational, expand, symbols

from reflection_first_split import (
    A,B,k,l,M,C,H,D,Z,E,F,G,I,J,t,s,r,c,alpha,u,v,P,h,
    h11,h10,h9,h6,R5,R3,R7,X6,X5,
)
from reflection_ratio import T,V,p,X,w

e,f0,W0,K2,Y2,T1,U0,L0,Z0,a0,Z1,v0=symbols("e f0 W0 K2 Y2 T1 U0 L0 Z0 a0 Z1 v0")
bb,ll,da,db,dc,dd=symbols("bb ll da db dc dd")
coords=[T1,W0,Y2,f0,U0,L0,K2,e]
sub={
    A:2*k+K2*e**2, B:bb*e, l:ll*e,
    H:e**3*Y2+K2*e**3*ll+k*bb*e, D:C*k-k**3+W0*e,
    Z:Z1, F:e*f0, G:1, J:k+ll*e**2*f0+e**2*T1,
    u:k*I+U0, v:v0, w:-M*E, P[11]:e**2*Y2, P[7]:e**2*C*Y2-e*T1,
    P[3]:L0+k*P[5], t:a0/e**2, alpha:1/e, s:f0/2, r:1/(2*e),
    c:a0**2*(1+e**2*Z0)/e**3,
}
zero={k:0,C:0,E:0,I:0,M:0,v0:0,Z1:-Rational(2,3),P[5]:0,P[6]:Rational(1,3),
      P[8]:0,bb:1,ll:-Rational(3,2),a0:Rational(3,4),da:0,db:0,dc:0,dd:0}
zero.update({P[ii]:0 for ii in (0,1,2,4)})
a=symbols('a')
zero.update({C:-2*a,M:3*a,E:3*a**2,I:3*a**2,v0:3*a,
             P[5]:2*a**2,P[4]:a**4,P[2]:a,P[8]:-4*a**3,P[1]:-14*a**3/3,P[0]:-a**5})
small=dict.fromkeys(coords,0)


def normalize(expr):
    return expand(expr.subs(sub,simultaneous=True))


def linear_part(expr):
    poly=expand(expr)
    assert poly.is_polynomial(e)
    const=poly.coeff(e,0)
    assert not expand(const.subs(small))
    top=expand(const.subs(zero))
    # Integral auxiliary coordinates need not yet be in the maximal ideal.
    # No nonlinear term in these seven survives at e=0 on the residue.
    assert Poly(top,*coords).total_degree()==1
    return expand(top+e*poly.coeff(e,1).subs(small).subs(zero))


def heads():
    # Taylor support after solving the two unit triangular slots.
    Y=expand(T*T*V+T*p)
    fixed={ll:-3*bb/2+da, I:-E-k*(C*k-k**3+W0*e)-(-3*bb/2+da)*e*Z1-M*C}
    rows={i:expand(normalize(Y.coeff(X,i)).subs(fixed)) for i in (25,23,21,19,17,15)}
    assert rows[25].diff(Z1)==3 and rows[21].diff(v0)==2
    b0=expand(Z1-(rows[25]-e**3*db)/3)
    b1=expand(v0-(rows[21].subs(Z1,b0)-e**3*dc)/2)
    assert not b0.has(Z1,v0) and not b1.has(Z1,v0)
    solved={v0:b1,Z1:b0}
    t17=expand(rows[17].subs(solved))
    assert t17.diff(P[5])==1
    slots=[]
    for i,power in [(23,2),(19,1),(15,0)]:
        eq=expand(rows[i].subs(solved))
        if i==15:
            eq=expand(eq.subs(P[5],P[5]-t17+e**3*dd))
        eq=expand(eq/e**power)
        if i==23:
            assert expand(eq.coeff(e,-1))==-182*da*k**3
            eq+=182*da*k**3/e
        if i==19:
            assert expand(eq.coeff(e,0).subs(small))==2002*da*k**5
            eq-=2002*da*k**5
        slots.append(linear_part(eq))
    return slots


def residues():
    row3=R3-k*R5-l*h6
    terms=[(h11,1),(R7,2),(row3,3),(h6,4),(X6-F*X5,1)]
    projected=[linear_part(normalize(expr*e**wt)) for expr,wt in terms]
    projected[0]-=e/27  # the constant part of the undisturbed R_11
    return projected


def tied_heads():
    """The two surviving even slots in the normalized high truncation."""
    a,b=symbols("a b")
    T0=X**12+a*X**8+b*X**6+X**5/3
    q8,r0=Poly(X**32,X).div(Poly(T0*T0,X))
    p0=r0.div(Poly(T0,X))[0]
    assert not p0.nth(11)
    fixed=expand(T0+p0.nth(10)*X**2/2+p0.nth(9)*X/2)
    assert fixed==T0+3*a*b*X**2+a*X
    PP,RR=Poly(expand(X**32-q8.as_expr()*fixed**2),X).div(Poly(fixed,X))
    W,L=Poly(fixed,X).div(q8)
    assert not PP.nth(10) and not PP.nth(9) and not PP.nth(11)
    assert PP.nth(7)==2*b and PP.nth(6)==6*a**2*b+Rational(1,3)
    cut={k:0,l:0,M:W.nth(0),A:0,B:0,C:q8.nth(4),H:0,D:q8.nth(2),
         Z:q8.nth(1),E:q8.nth(0),F:L.nth(6),G:L.nth(5),I:L.nth(4),
         J:L.nth(3),u:L.nth(2),v:L.nth(1),w:L.nth(0),r:alpha/2,s:alpha*L.nth(6)/2}
    for ii in range(12):
        if P[ii]:
            cut[P[ii]]=PP.nth(ii)
    assert cut[F]==3*b and cut[G]==1
    assert expand((X6-F*X5).subs(cut,simultaneous=True))==Rational(1,3)
    eq10=expand((h10-F*(h9-A*h11)).subs(cut,simultaneous=True))
    assert expand(eq10-alpha**2/4+t/3-9*b**3*alpha)==0
    assert RR.nth(11).subs(b,0)==-Rational(1,27)
    cut0={x0:expand(val.subs(b,0)) if hasattr(val,'subs') else val for x0,val in cut.items()}
    for slot in [C,M,I,E,v,*[P[ii] for ii in (0,1,2,4,5,6,8)]]:
        key=v0 if slot==v else slot
        assert expand(cut0[slot]-zero[key])==0
    print("Tied sixth and eighth slots: the same two projections, matrix and R11.")


def initial():
    cut={k:0,l:0,M:0,A:0,B:0,C:0,H:0,D:0,Z:-Rational(2,3),E:0,
         F:0,G:1,I:0,J:0,u:0,v:0,w:0,r:alpha/2,s:0}
    cut.update({value:0 for value in P if value!=0})
    cut[P[6]]=Rational(1,3)
    assert expand((X6-F*X5).subs(cut,simultaneous=True))==Rational(1,3)
    assert expand((T*T*V+T*p).subs(cut,simultaneous=True))==X**32+X**11/27
    assert expand((h10-F*(h9-A*h11)).subs(cut,simultaneous=True))==alpha**2/4-t/3
    print("Residual double division and initial sixth and tenth rows verified.")


def pole():
    b,a=symbols('b a')
    d6,d5,d3,d2,d1=symbols("d6 d5 d3 d2 d1")
    T1=X**12-b*X**9/2+a*X**8+d6*X**6+d5*X**5+d3*X**3+d2*X**2+d1*X
    Q,R=Poly(X**32,X).div(Poly(T1*T1,X))
    PP=R.div(Poly(T1,X))[0]
    M0,L1=Poly(T1,X).div(Q)
    sub0={}
    for poly,var in zip((L1.nth(6),L1.nth(5)-1,PP.nth(11),PP.nth(10),PP.nth(9)),
                        (d6,d5,d3,d2,d1)):
        val=expand(poly.subs(sub0))
        assert val.diff(var).is_number and val.diff(var)
        sub0[var]=expand(var-val/val.diff(var))
    assert list(sub0.values())==[-b**2/4,a*b+Rational(1,3),5*b**3/8,
                                 -15*a*b**2/4-b/2,6*a**2*b+a]
    cut={k:0,l:-3*b/2,M:M0.nth(0),A:0,B:b,C:Q.nth(4),D:Q.nth(2),
         H:0,Z:Q.nth(1),E:Q.nth(0),F:0,G:1,I:L1.nth(4),J:L1.nth(3),
         u:L1.nth(2),v:L1.nth(1),w:L1.nth(0),s:0,r:alpha/2}
    for ii in range(12):
        if P[ii]:
            cut[P[ii]]=PP.nth(ii)
    def eval0(poly):
        return expand(poly.subs(cut,simultaneous=True).subs(sub0))
    assert eval0(alpha*J+P[7])==expand(5*b**3*(2*a+alpha)/2)
    proj=eval0(X6-F*X5)
    assert proj.subs({a:-1/(4*b),alpha:1/(2*b)})==Rational(1,48)
    print("At a fourth-slot pole with bounded alpha, the obstructing projection equals 1/48.")


def matrix():
    rows=heads()+residues()
    mat=Matrix(rows).jacobian(coords)
    assert mat*Matrix(coords)==Matrix(rows)
    assert mat.det()==Rational(337287,65536)
    assert Matrix([[12150,70389,43983,117828,21060,50112,-8496,-8262]])*mat==Matrix([[0]*7+[112429]])
    print("Normalized variables:",coords)
    print(mat)
    print("Determinant",mat.det(),"; last pivot numerator 112429.")


if __name__=="__main__":
    initial()
    tied_heads()
    pole()
    matrix()
