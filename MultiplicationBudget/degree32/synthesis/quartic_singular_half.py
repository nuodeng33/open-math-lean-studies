from flint import fmpq_mpoly_ctx, fmpq
from quartic_singular_balanced import rows
from quartic_sextic_radius import division


def main():
    R,n,g,D=rows()
    w,iw,d,u,v=R.gens()
    val=lambda f:f.subs({0:fmpq(1,2),1:2,2:0,3:0,4:0})
    # Restore the original physical coefficients by undoing the two
    # nonzero scalar normalizations. The quartic displacement drops out.
    assert val(D[2]+3*D[4]/2)==4 and val(D[1]+3*D[4]/2)==4
    assert val(g[9]) and val(n[11])
    C=fmpq_mpoly_ctx.get(('i','b','z','F','B','l'))
    i,b,j,F,B,l=C.gens();zero,one=C.constant(0),C.constant(1)
    divisor={1:i,0:b}
    q,re=division([zero]*16+[one],divisor,6);source=[zero]*15
    for k,h in enumerate(q):
        for m,c in ((4,B+l),(2,F),(0,j)):source[k+m]-=c*h
    source[14]+=3*B+2*l
    _,r=division(source,divisor,6);r[2]-=B*re[4]
    assert [r[1]/i,r[2],r[3]/i,r[4],r[5]/i]==[-4*b*F,-3*i*i*F,2*b*B,2*b*j-i*i*l,2*j]
    print("At the half-resonance the two raw low shifts start at 4a,4b; the zero-D8/physical-scale chart with unit D5/L has no centre.")


if __name__=="__main__":
    main()
