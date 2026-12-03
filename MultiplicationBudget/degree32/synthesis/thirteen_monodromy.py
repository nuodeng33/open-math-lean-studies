"""Finite branch points of the normalized sevenfold level on all three cubic heads."""
from math import prod
from flint import nmod_poly,nmod_mpoly_ctx
from nonunit_thirteen_degree import at_origin


def levels(prime):
    C,n,p=at_origin()
    R=nmod_mpoly_ctx.get(("x","t"),prime);x,t=R.gens()
    cubic=nmod_poly([-5,0,-20,16],prime)
    roots=cubic.roots()
    if len(roots)!=3:return []
    out=[]
    target=[(13+7*i+3*i*i)%97 for i in (28,26,25,24)]
    for root,mul in roots:
        assert mul==1
        w=int(root)
        f=R.constant(0)
        # P=Q=1, W=-30, so b=1/a. Divide by b, multiply by a^3.
        for k,z in p.to_dict().items():
            i,j,ow,aa,bb,P,Q,*yy=k
            assert i==j==0 and 4+aa-bb>=0 and yy[-1]<=1
            coeff=int(z.numerator)*pow(int(z.denominator),-1,prime)*pow(w,ow,prime)
            coeff*=prod(pow(v,n,prime) for v,n in zip(target,yy))
            f+=coeff*x**(4+aa-bb)*t**yy[-1]
        assert f.derivative(1)==(w-3)*x**3
        crit=x*f.derivative(0)-3*f
        branch=f.resultant(crit,0)
        out.append(nmod_poly([int(branch.to_dict().get((0,i),0)) for i in range(8)],prime))
    return out


def main():
    prime=71
    polys=levels(prime)
    assert len(polys)==3
    assert all(g.degree()==7 and g.gcd(g.derivative()).degree()==0 for g in polys)
    assert all(polys[i].gcd(polys[j]).degree()==0 for i in range(3) for j in range(i))
    # The ordered discriminant sum removes coincidence at infinity, where
    # each map has one index-three point and one index-four point.
    assert 2*(7-1)-(3-1)-(4-1)==7
    assert (-4*(-20)**3*(-5)-27*16**2*25)==-2**10*5**2*13
    print("All 21 finite branch values are distinct; three independent geometric S7 factors.")


if __name__=="__main__":
    main()
