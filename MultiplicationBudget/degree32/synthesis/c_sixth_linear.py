"""C vertical Y6 at a dominant linear coefficient.
Check monomial weights over the whole cone and an exact last gcd.
"""
from c_fifth_escape import *
from c_mixed_vertical import U,V as ratio,T,Y,J,i6,i5,i3,ctx,p4


# v=1 physically. In the previous encoding the X slot was U*ratio.
v0=qs[0]
v1=i6*t5-i5*t6
v2=i3*t5-i5*t3
S,H=c,J


def phys(f,e=-1):
    def key(m):
        assert m[3]>=m[4] and (e<0 or e>=m[5])
        return (*m[:3],m[3]-m[4],0,m[5] if e<0 else e-m[5],*m[6:])
    # Several monomials may agree after v=1.
    out={}
    for m,cf in f.to_dict().items():
        k0=key(m)
        out[k0]=out.get(k0,0)+cf
    pp=ctx.from_dict({mm:v0 for mm,v0 in out.items() if v0})
    if e<0:
        return pp
    args=list(ctx.gens())
    args[0]+=T/4
    args[1]+=Y/4
    args[3]+=D*T/8
    args[8]=T*Y/8-J/2
    return pp.compose(*args)


def weight(m,wt):
    # t has weight two, for integral checks.
    return (sum(int(i)*j for i,j in zip(m,wt))+
            sum(i*j for i,j in zip(m[6:],[4,6,10,8,*range(12,66,2)])))


def finite():
    # The minimum weights also bound any faster escape, by taking
    # the maximum of the five indicated inverse weights.
    def ht(f,wt,n,lead):
        p=phys(f)
        assert min(weight(m,wt) for m in p.monoms())>=n
        assert ctx.from_dict({m:k for m,k in p.to_dict().items()
                              if weight(m,wt)==n})==lead
    wt=(4,6,8,5,0,9)
    ht(v0,wt,8,4*D-10*A**2+4*A*T-p4)
    ht(v2,wt,9,-6*c+3*(5*A-T)*U)
    ht(v1,wt,10,3*(20*A*B-4*A*Y-4*B*T-2*J+T*Y)/4-3*U**2)
    ht(j7,wt,6,3*(-4*B+Y)/4)
    ht(g,wt,18,phys(g))
    ht(h,wt,10,(20*A*B-5*A*Y-5*B*T+2*J+T*Y)/2)
    ht(r11,wt,5,3*U/2)
    ht(n2,wt,0,-3*one/8)
    print("Linear finite chart: bounds, low pivots and high rows checked.")


def estimate(f,e,base,level,lead=0):
    # Penalize s,u by l, d by k, a by beta+l where beta=min(6,k+l,4l).
    # The tested difference is affine on each of three polygons in l,k.
    # The vertex at l=0 may give equality. A zero at l=0 is harmless, since l>0.
    p=phys(f,e)-lead
    for ll,kk in [(0,0),(sp.Rational(3,2),0),(sp.Rational(3,2),sp.Rational(9,2)),(5,0),(5,1)]:
        beta=min(6,kk+ll,4*ll)
        wt=(beta+ll,6,kk,ll,0,ll)
        need=base*beta+level*ll
        for m in p.monoms():
            assert weight(m,wt)>=need+(sp.Rational(1,2) if ll>0 else 0), (str(m),ll,kk,need,weight(m,wt))


def infinite():
    # For the a pivot, separate terms divisible by a and use that its
    # linear coefficient is a unit. Check a=0 on the whole cone.
    v1p=phys(v1,3)
    assert v1p.derivative(0).subs(dict.fromkeys([0,1,3,5,*range(6,37)],0))==-6
    assert v1.degrees()[5]==3
    for ll,kk in [(0,0),(sp.Rational(3,2),0),(sp.Rational(3,2),sp.Rational(9,2)),(5,0),(5,1)]:
        for m in v1p.monoms():
            if not m[0]:
                assert weight(m,(0,6,kk,ll,0,ll))>=min(6,kk+ll,4*ll)+ll
    estimate(v2,3,0,2,3*H/4-6*S**2-18*S*U)
    estimate(r11,0,0,1,3*U/2)
    estimate(jred+3*c*D*r11/2,1,1,0,3*B+2*D*S+33*D*U/4+2*U**3*S)
    estimate(c*v0+2*v1,3,1,1,-32*D*S**2+24*D*S*U-24*B*S+24*B*U-3*D*H/2+28*U**3*S**2-6*U**2*S**3)
    # The remainder g - 3 d h / 2 is O(t^9) for the original a=O(t^2).
    assert all(weight(m,(4,6,0,0,0,0))>=18 for m in phys(g-3*D*h/2,0).monoms())
    print("Infinite linear chart: exact cone inequalities checked.")
def thin():
    # L=|u| > |t|^(3/4), s=o(L).
    # Top constant coefficient of v2 has weight >=10;
    # terms containing s start at -18*s*U (mod s^2).
    for m in phys(v2,3).monoms():
        if m[5]==0:
            assert weight(m,(4,6,0,0,0,0))>=10
    p1=phys(v2,3).derivative(5).subs(dict.fromkeys([0,1,2,5,*range(6,37)],0))
    assert p1==-18*U
    for ll in (0,sp.Rational(3,2)):
        wt=(6+ll,6,6-ll,ll,0,10-ll)
        for f,e,base,lead0 in [
             (v1,3,6+ll,-6*A+6*B*U),
             (jred+3*c*D*r11/2,1,6,3*B+33*D*U/4),
             (c*v0+2*v1,3,6+ll,24*B*U)]:
            for m in (phys(f,e)-lead0).monoms():
                assert weight(m,wt)>=base+(sp.Rational(1,2) if ll else 0),(m,base,weight(m,wt))
    print("Thin chart higher terms checked.")


def last():
    # Both possible u~s scales t^(3/4) and t^(5/2) have s*Z bounded below
    # in the first case and bounded in the second.
    for ll in (sp.Rational(3,2),5):
        wt=(6+ll,6,6-ll,ll,0,ll)
        for f,e,base,lead0 in [
            (P,2,2*ll,7*S**2/4+9*S*U-3*J/8 if ll==5 else 7*S**2/4+9*S*U),
            (Q,1,2*ll,3*S*U-J/4 if ll==5 else 3*S*U),
            (Q2,0,10,H/8),
            (n1,1,0,-3*one/4),(n2,1,ll,-3*(S+2*U)/8),
            (J1,0,0,-5*one/4),(J2,0,ll,-5*U/4),
            (t5,0,0,-3*one/2),(ps0[1],2,ll,0),(ps1[1],0,0,0)]:
            for m in (phys(f,e)-lead0).monoms():
                assert weight(m,wt)>base,(m,base,weight(m,wt))
    print("Final scalar projection and fifth-slot estimates checked.")

def final_gcd():
    w=sp.Symbol("w")
    j0=8+24*w
    b0=-sp.Rational(2,3)-11*w/4
    eq0=-32+24*w-24*b0+24*b0*w-3*j0/2
    fsc=2*(-5*Z*w/4-3*(1+2*w)/8)*(-5*Z/4-sp.Rational(3,4))
    fsc-=Z*((7+36*w)/4-3*j0/8+Z*(3*w-j0/4)+Z**2*j0/8)
    poly=33*w**2-19*w+14
    cubic=1293*w**3+1362*w**2+454*w+48
    assert sp.expand(eq0+2*poly)==0
    assert sp.cancel(fsc.subs(Z,3*w/j0)-3*cubic/(256*(3*w+1)**2))==0
    unit([poly,cubic],(w,))
    print("Residual quadratic and cubic are coprime.")


if __name__=="__main__":
    finite()
    infinite()
    thin()
    last()
    final_gcd()
