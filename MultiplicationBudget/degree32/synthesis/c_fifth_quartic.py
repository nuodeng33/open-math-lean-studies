"""Final Y5 wall. Reuse the horizontal quartic determinants at a new
scale. Direct verification over Q, no special values for high labels."""
from c_fifth_tie import sp, s, t3, t5, t6, qs, r11, h, g, jred, verify, unit
from c_mixed_vertical import U,V as V0,i6,i5,i3
a,u,b,v,y,t,j,p,n,z=sp.symbols("a u b v y t j p n z")
def large(f):
 # T = t, Y=y, J=j
 ss=0
 for mm,cf in f.to_dict().items():
  A0,B0,D0,U0,V0,C0,T0,Y0,J0,P4,*pi=mm
  assert U0>=V0
  # Suppressed odd slots are o(b), T is o(u), J is o(ub).
  # Keep every possible leading monomial before deleting those slots.
  oo=B0+V0+Y0+J0+sum(pi[1::2])
  assert oo%2
  wt=(2,2,1,1,1,2,3)
  order=sum(h*v0 for h,v0 in zip(wt,[A0,U0-V0,B0,V0,Y0,T0,J0]))+4*P4+sum(i*e for i,e in enumerate(pi,6))
  if order>3:continue
  assert order==3
  if V0 or Y0 or J0 or T0:continue
  ss+=sp.Rational(str(cf))*a**A0*b**B0*u**(U0-V0)*v**V0*s**C0*t**T0*y**Y0*j**J0*sp.Symbol('p4')**P4*sp.prod(sp.Symbol('p'+str(i))**jj for i,jj in enumerate(pi,6) if jj)
 return sp.expand(ss)
ct=[t3-V0*U*t6-U*t5,qs[0],qs[1],i3-U*i5-U*V0*i6,r11,h,g,jred,i5,i6]

def two(f):
    # projection to terms with only one odd slot, recording T,Y,J.
    # After dividing by t_phys^3 * Y29/4, t in this code denotes
    # the physical Y30. Both t and the shifted H have weight two.
    ans=0
    for mm,cf in f.to_dict().items():
        A0,B0,D0,U0,V0,C0,T0,Y0,J0,P4,*pi=mm
        assert U0>=V0
        oo=B0+V0+Y0+J0+sum(pi[1::2])
        assert oo%2
        if oo>1 or P4 or any(pi) or T0+J0>1:continue
        ans+=sp.Rational(str(cf))*a**A0*b**B0*u**(U0-V0)*v**V0*s**C0*t**T0*y**Y0*j**J0
    return sp.expand(ans)
hh,bb,vv=sp.symbols("H bb vv")
ps=[a*bb,a*vv+u*bb,u*vv]
def cent(f):
    x0=sp.expand(two(f).subs({a:a+t/4,u:u+t/8,b:bb+1,y:4,v:vv+sp.Rational(1,2),j:(t-hh)/2}, simultaneous=True))
    return sp.expand(sum(w for w in sp.Add.make_args(x0) if not (sum(w.as_powers_dict()[i] for i in (hh,t)) and sum(w.as_powers_dict()[i] for i in (a,u,t,hh))>1)))

def small():
    # All low-order parts are read directly from the universal polynomials.
    f0,f1,f2,f3,f4,f5=[cent(f) for f in ct[:6]]
    fs=[f0,f1,f2,f3,f4,f5]
    def au(term):
        return sum(term.as_powers_dict()[i] for i in (a,u))
    def low(f):
        return sum(w for w in sp.Add.make_args(f) if au(w)<3)
    for f in fs:
        assert all(au(w)!=2 for w in sp.Add.make_args(f))
    verify([f.subs({a:0,bb:0,vv:0,hh:0}) for f in fs],
           [0,-2*u**3,3*u**3*(6*s+u**2-5)/2,u**3*(4*s+u**2-2),0,0])
    verify([(f0-low(f0)).subs({bb:0,vv:0})],[5*a**2*(a+6*u)/32])
    p,q,r=ps
    d0=5*p-2*q+4*r
    e=sp.Matrix([75*s**2-180*s+69,-30*s**2+136*s-66,12*s**2-80*s+52])
    f=s*sp.Matrix([9*s**2-75*s+45,6*s**2+30*s-34,4*s**2-12*s+20])
    w=sp.Matrix(ps)
    verify([low(ff).subs(hh,d0) for ff in fs],
           [0,-e.dot(w)/2,6*(s-2)*(s**2+2*s-1)*(a*vv-bb*u),
            -f.dot(w)/2,3*(5*p-6*q+4*r)/4,(15*p+2*q-4*r)/2])
    assert sp.expand(low(f0)-3*(d0-hh)/4)==0
    print("Normalized leading rows coincide with the earlier horizontal matrices.")

    # u dominates a, and the two odd perturbations disappear to leading order.
    B,V,W,D=sp.symbols("B V W D")
    g0,g1,g2,g3,g4,g5=[sp.expand(low(ff).subs({a:0,u:1,bb:B,vv:V,hh:W})) for ff in fs]
    g1-=2*D
    g2+=3*(6*s-5)*D/2
    g3+=(4*s-2)*D
    eqs=[g0,g1,g2,g3]
    for last in (g4,g5):
        mat=sp.Matrix(eqs+[last]).jacobian([B,V,W,D])
        import itertools
        minors=[sp.expand(mat[list(indices),:].det()) for indices in itertools.combinations(range(5),4)]
        unit(minors,(s,))
    inf=[g0,g1.coeff(s,2),g2.coeff(s,3)+9*D,g3.coeff(s,3)+4*D]
    verify(inf,[3*(-W-2*B+4*V)/4,(-3*W+24*B)/2,-6*B+9*D,(-W-8*B+8*D)/2])
    assert sp.Matrix(inf).jacobian([B,V,W,D]).det()!=0
    print("Two finite-constant pencils have rank four. The infinity matrix is invertible.")


def run():
    verify([large(ff) for ff in (ct[0],r11,h)],
           [b*(60*a-5*b**2-24*u)/16,5*b*(6*a+7*b**2-12*u)/16,10*a*b])
    print("Three unbounded B leading terms checked.")
    small()
    from c_horizontal_complete import eliminate
    eliminate()


if __name__=="__main__":
    run()
