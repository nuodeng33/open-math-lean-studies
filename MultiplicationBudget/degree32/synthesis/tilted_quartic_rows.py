"""Two exact missing slots on the tilted line when the quadratic displacement is strong."""
from flint import fmpq_mpoly_ctx
from quartic_sextic_radius import division


def main():
    R=fmpq_mpoly_ctx.get(("p","r","i","b"))
    p,r,i,b=R.gens()
    d={4:p,2:r,1:i,0:b}
    _,rem=division([R.constant(0)]*16+[R.constant(1)],d,6)
    u=p**4-6*p*p*r+4*p*b+3*r*r
    v=2*p**3-3*p*r+b
    assert rem[3]==-i*u and rem[5]==2*i*v
    assert 3*u-12*p*v==9*r*r+18*p*p*r-21*p**4
    assert 3*u-12*p*v==(3*r+3*p*p)**2-30*p**4
    R5=fmpq_mpoly_ctx.get(("p","r","i","j","b"))
    p,r,i,j,b=R5.gens()
    _,full=division([R5.constant(0)]*32+[R5.constant(1)],{8:p,4:r,2:i,1:j,0:b},12)
    u=p**4-6*p*p*r+4*p*b+3*r*r
    v=2*p**3-3*p*r+b
    assert [full[k] for k in (11,10,9,7,6,5)]==[2*i*j,2*i*v+j*j,2*j*v,-4*i*j*p,-i*u-2*p*j*j,-j*u]
    print("Two exact remainders linear in i. Their common vanishing gives a square root of 30 if p is nonzero.")


if __name__=="__main__":
    main()
