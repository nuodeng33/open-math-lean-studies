"""Balanced K^3/2 poles over the cubic target, with finite quartic coefficients."""
from a_real_finite_flag import sp,cv,sy,oriented,x,y,h,G,P,Q
from a_critical_potential import sign_at

T=sy[36]
A,B=sy[6],sy[5]
S13,S14=sy[20:22]
s=sp.Symbol("s")
M=495616*s**6+571904*s**5+223488*s**4+28352*s**3-1264*s**2-278*s+9
M0=M.subs({s:h*h})
D=2*G-2*h**2-1
C=(4*G**2+4*G*h*h-G+4*h*h)/2


def polynomials():
    # t=1/sqrt(K), alpha=t^-3, eps=t, delta=1, R_j/alpha=t^3 R_j.
    sub={0:0,35:1,**{j:0 for j in range(22,35)}}
    pol=[cv(oriented(i).subs(sub)) for i in range(7)]
    ep=[cv(oriented(i).derivative(0).subs(sub)) for i in range(7)]
    assert [cv(oriented(i).derivative(22).subs({35:1})) for i in range(7)]==[0]*6+[2*sy[0]**3*x]
    assert sp.expand(pol[5]-C*(P*y-Q*x))==0
    assert sp.expand(P*pol[2]-Q*pol[1]-D*(P*y-Q*x))==0
    for i in range(7):
        assert all(mm[4]<=(0 if i==0 else 1 if i<4 else 2) for mm in oriented(i).monoms())
    return pol,ep


def zero_axis(pol,ep):
    assert sp.expand(y*pol[1]-x*pol[2]-h*(h*h+sp.Rational(3,4))*(P*y-Q*x))==0
    pt={P:0,Q:0,h:0,G:sp.Rational(1,2),T:8*x*y}
    assert all(sp.expand(f.subs(pt))==0 for f in pol[:6])
    assert sp.expand(pol[6].subs(pt)+8*x*x*y)==0
    # Differentiate T=3(PQ-H)/4 at P=Q=0, using fixed S14,S13.
    mat=sp.Matrix(pol[:6]).jacobian([G,h,P,Q,y]).subs(pt)
    assert sp.factor(mat.extract([1,3,4,5,0],list(range(5))).det())==-9*x**4*y*y/2
    j=sp.factor(mat.extract([1,3,4,5,0],list(range(5))).det())
    print("Axis determinant",j)
    r1=sp.factor((y*ep[1]-x*ep[2]).subs(pt))
    f=sp.cancel(4*x**3*r1.subs({y:s/x}))
    assert sp.Poly(f,x).degree()==6 and f.coeff(x,6)==4*B and f.subs({x:0})==4*s**3
    assert f.diff(sy[16])==x**4
    assert not f.has(T)

def main_chart(pol,ep):
    values={x:P*x,y:Q*x,T:2*P*Q*x**2/(h**2+sp.Rational(1,4)),
            G:h**2+sp.Rational(1,2)-h*(h**2+sp.Rational(3,4))/(2*x)}
    eqs=[sp.cancel(f.subs(values,simultaneous=True)) for f in pol]
    assert not any(eqs[j] for j in (0,1,2,5))
    f,v=[sp.cancel(eqs[j]/(P*Q)) for j in (3,4)]
    ff,vv=[sp.fraction(z)[0] for z in (f,v)]
    assert sp.expand(sp.resultant(ff,vv,x)-16*h**2*(4*h**2+3)*M0)==0
    assert sp.gcd(M0,M0.diff(h))==1
    linear=sp.expand(ff*vv.diff(x,2)-vv*ff.diff(x,2))
    X=sp.solve(linear,x)[0]
    def rd(v):
        n,m=sp.fraction(sp.cancel(v.subs({x:X})))
        return sp.factor(sp.rem(n*sp.invert(m,M0,h),M0,h))
    def unit(v):
        return sp.gcd(rd(v),M0,h)==1
    assert unit(linear.diff(x)) and rd(f)==rd(v)==0
    assert unit(ff.diff(x)*vv.diff(h)-ff.diff(h)*vv.diff(x))
    assert unit(x) and unit(D.subs(values,simultaneous=True))
    kap=1-sp.Rational(8,3)*x**2/(h*h+sp.Rational(1,4))
    mu=-eqs[6]/(P**2*Q)/(2*x*kap)
    assert unit(kap) and unit(mu)
    # Cw denotes the product P Q = H / kap.
    Cw=sp.Symbol("Cw")
    z=sp.cancel((D*ep[5]-C*(P*ep[2]-Q*ep[1])).subs(values,simultaneous=True))
    z9=sp.factor(z.diff(sy[16])/P)
    assert unit(z9)
    Z=sp.cancel(z/z9)
    p6=sp.cancel(Z.subs({A:(S14-P)/4,B:(S13-Q)/4}).subs({Q:Cw/P})*P**3)
    coeff=sp.Poly(p6,P)
    assert coeff.degree()==6 and sp.cancel(p6.diff(sy[16])-P**4)==0
    unit0=sp.cancel(coeff.nth(0)/Cw**3)
    assert unit(unit0) and not (unit0.free_symbols-{x,h})
    assert rd(4*coeff.nth(6)/S13-unit0)==0
    # The two positive roots of M and the sign of R3/H.
    checks=[rd(kap),rd(mu)]
    signs=[]
    for interval,n in sp.Poly(M0,h).intervals(eps=sp.Rational(1,10**18)):
        assert n==1
        signs.append(tuple(sign_at(c,h,interval) for c in checks))
    assert signs==[(-1,-1),(1,-1),(1,-1),(-1,-1)]
    print("Twelve h roots, six simple p roots over each; real signs",signs)
    assert 12*6+6==2*39 and 39*6==234


if __name__=="__main__":
    rows=polynomials()
    zero_axis(*rows)
    main_chart(*rows)
