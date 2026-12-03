"""First remaining low row on a horizontal slice, with Cramer numerators."""
from even_axis_first import first
from flint import nmod_mpoly_ctx


def compute(a0,b0,p,omit=4):
    R,f,g,minor,M=first()
    pR=nmod_mpoly_ctx.get(("c","v"),p)
    c,v=pR.gens();zero,one=pR.constant(0),pR.constant(1)
    inv=lambda x:pow(int(x),-1,p)
    def red(h):
        S=h.subs({0:a0,1:b0}).to_dict()
        return {(int(m[2]),int(m[3]),int(m[4])):int(z.numerator)*inv(z.denominator)%p for m,z in S.items()}
    def rat(h,i):return pR.from_dict({(m[0],m[1]):n for m,n in h.items() if m[2]==i})
    ff=red(f);den=rat(ff,1);num=-rat(ff,0)
    def lift(h,k):
        d=red(h)
        assert max(j for i,l,j in d)<=k
        return sum((rat(d,i)*num**i*den**(k-i) for i in range(k+1)),zero)
    hg=lift(g,5)
    # All 4x4 cofactors are taken at a single common t-degree.
    import itertools
    def det(m):
        n=len(m);total=zero
        for perm in itertools.permutations(range(n)):
            sign=(-1)**sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
            acc=sign*one
            for i,j in enumerate(perm):acc*=m[i][j]
            total+=acc
        return total
    mat=[]
    for rr in M[:omit]+M[omit+1:]:
        dd=max(int(r.degrees()[4]) for r in rr)
        mat.append([lift(r,dd) if r else zero for r in rr])
    cof=[(-1)**j*det([row[:j]+row[j+1:] for row in mat]) for j in range(5)]
    # Cancel common curve-independent polynomial factors.
    ds=cof[0]
    for f in cof[1:]:ds=ds.gcd(f)
    assert ds.degrees()==(0,0)
    cof=[f//ds for f in cof]
    E,L2,L1,L0,Z=cof
    S=-((b0*inv(4)+3*a0*inv(4)-inv(16))*E+
        (-3*b0+11*a0-19*inv(4))*Z-3*L2-2*L1)*inv(10)
    # N3 from native QQ equations, reduced by the universal high pivots.
    from even_axis_native import build
    ctx,rs=build(p);X=list(ctx.gens())
    X[-1]=rs[6].subs({11:0});X[7]=rs[7].compose(*X).subs({7:0})*inv(2)
    row=rs[9].compose(*X).subs({2:b0,3:a0})
    residual=zero
    for m,k in row.to_dict().items():
        i,j,s=[int(m[x]) for x in (5,6,9)]
        assert sum(m)==i+j+s and i+j+s<=2
        residual+=int(k)*E**i*L2**j*S**s*Z**(2-i-j-s)
    return pR,hg,residual,cof,den,num


def main():
    from flint import nmod_poly, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
    p=1009
    common=None
    for omit in range(5):
        R,hg,res,cof,den,num=compute(2,3,p,omit)
        elim=hg.resultant(res,1)
        if omit==4:
            assert elim.degrees()==(428,0)
        common=elim if common is None else common.gcd(elim)
    ff=nmod_poly([int(common.to_dict().get((i,0),0)) for i in range(common.degrees()[0]+1)],p)
    remaining=[];exception=[]
    for poly,m in ff.factor()[1]:
        if m==1:remaining.append(poly)
        else:
            assert m==40
            exception.append(poly)
    assert sorted(f.degree() for f in remaining)==[4,4,26,55,73]
    assert sorted(f.degree() for f in exception)==[1,2]

    # Recover the unique v and the signed direction at every one of
    # the 162 geometric points. All localization conditions are tested.
    for prime in remaining:
        field=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,prime))),
                             fq_type="FQ_NMOD",check_modulus=False)
        ring=fq_default_poly_ctx(field);c=field.gen()
        def polynomial(f):
            a=[field.zero()]*(f.degrees()[1]+1)
            for (i,j),val in f.to_dict().items():a[j]+=field(int(val))*c**int(i)
            return ring(a)
        hh=polynomial(hg);q=hh.gcd(polynomial(res))
        norm_cf=elim.to_dict()
        norm_pol=nmod_poly([int(norm_cf.get((i,0),0)) for i in range(429)],p)
        assert not norm_pol%prime and norm_pol%(prime*prime)
        assert q.degree()==1
        v=-q[0]/q[1]
        eval_at=lambda f:polynomial(f)(v)
        pivot=eval_at(den)
        assert not pivot.is_zero() and not hh.derivative()(v).is_zero()
        t=eval_at(num)/pivot
        E,_,_,_,Z=[eval_at(f) for f in cof]
        assert not Z.is_zero() and not E.is_zero()
        ee,lo,li=[eval_at(cof[i])/Z for i in (0,1,2)]
        a,b=field(2),field(3)
        S=-((b/4+3*a/4-field(1)/16)*ee-3*b+11*a-field(19)/4-3*lo-2*li)/10
        w=a-field(3)/8+S/2
        assert not w.is_zero()
        D=ring([t,v,c,b,a,-field(1)/2,field(1)])
        y=ring.gen()
        assert not ((y**16)%D)[5].is_zero()
    # Certified specializations of the same primitive norm divisor.
    def cycle_type(a,b,prime):
        sup=None
        for j in range(5):
            ctx,h,r,*_=compute(a,b,prime,j)
            norm=h.resultant(r,1)
            if j==4:assert norm.degrees()==(428,0)
            sup=norm if sup is None else sup.gcd(norm)
        d=int(sup.degrees()[0]);cf=sup.to_dict()
        ff=nmod_poly([int(cf.get((i,0),0)) for i in range(d+1)],prime)
        factors=ff.factor()[1]
        assert all(m in (1,40) for _,m in factors)
        assert sum(f.degree() for f,m in factors if m==40)==3
        assert sum(f.degree() for f,m in factors if m==1)==162
        return sorted(f.degree() for f,m in factors if m==1)
    assert cycle_type(0,2,211)==[1,64,97]
    assert cycle_type(0,5,1009)==[1,1,2,3,37,51,67]
    assert cycle_type(0,2,1009)==[1,1,1,3,6,9,23,118]
    def subset_sums(degrees):
        values={0}
        for d in degrees:
            values |= {v+d for v in values}
        return values
    assert subset_sums([4,4,26,55,73]) & subset_sums([1,64,97])=={0,162}
    print("At a=2,b=3 mod 1009 the five chart resultants have 162 simple common roots away from the cubic base locus.")
    print("All 162 give distinct genuine points on the first low quadratic section with unit guards.")


if __name__=="__main__":
    main()
