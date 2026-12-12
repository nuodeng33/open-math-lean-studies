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


def initial():
    cut={k:0,l:0,M:0,A:0,B:0,C:0,H:0,D:0,Z:-Rational(2,3),E:0,
         F:0,G:1,I:0,J:0,u:0,v:0,w:0,r:alpha/2,s:0}
    cut.update({value:0 for value in P if value!=0})
    cut[P[6]]=Rational(1,3)
    assert expand((X6-F*X5).subs(cut,simultaneous=True))==Rational(1,3)
    assert expand((T*T*V+T*p).subs(cut,simultaneous=True))==X**32+X**11/27
    assert expand((h10-F*(h9-A*h11)).subs(cut,simultaneous=True))==alpha**2/4-t/3
    print("Residual double division and initial sixth and tenth rows verified.")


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
    matrix()
