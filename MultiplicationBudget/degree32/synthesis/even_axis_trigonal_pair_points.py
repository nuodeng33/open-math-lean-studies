"""Check every one of the 198 simple zeros in its finite residue field."""
from functools import reduce
from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx
from even_axis_trigonal_pair import PRIME, family, scalar_part, univariate


def verify():
    p=PRIME
    ring,(F,B,G),pens,_,good=scalar_part(p)
    source,_,_,d,n,_=family()
    def coeff(h,j):
        return ring.from_dict({(s,k,0):v for (s,k,c),v in h.to_dict().items() if c==j})
    f,b=([coeff(h,j) for j in range(deg+1)] for h,deg in ((F,3),(B,2)))
    ell=f[1]*b[2]**2-f[3]*b[0]*b[2]-f[2]*b[1]*b[2]+f[3]*b[1]**2
    top=ring.from_dict({(s,0,0):v for (s,k,c),v in pens[0].to_dict().items() if k==15})
    assert not good.gcd(univariate(top,p)).degree()
    assert not good.gcd(univariate(pens[0].resultant(ell,1),p)).degree()
    degrees=[]
    for factor,exp in good.factor()[1]:
        assert exp==1
        K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,factor.coeffs()))),var='w')
        Z=fq_default_poly_ctx(K);ss=K.gen()
        def at_sk(h,kk=None):
            j=1 if kk is None else 2
            vec=[K.zero() for _ in range(h.degrees()[j]+1)]
            for (r,k,c),v in h.to_dict().items():
                if j==1:
                    assert c==0
                    vec[k]+=int(v)*ss**r
                else:
                    vec[c]+=int(v)*ss**r*kk**k
            return Z(vec)
        q=reduce(lambda z,w:z.gcd(w),map(at_sk,pens))
        assert q.degree()==1
        kk=-q[0]/q[1]
        h=reduce(lambda z,w:z.gcd(w),(at_sk(g,kk) for g in (F,B,G)))
        assert h.degree()==1
        cc=-h[0]/h[1]
        vals={1:cc,2:K(3),3:K(2),9:ss,10:kk}
        def ev(z):
            val=K.zero()
            for mon,v in z.to_dict().items():
                term=K(int(v.numerator))/K(int(v.denominator))
                for j,a in enumerate(mon):
                    if a:term*=vals[j]**a
                val+=term
            return val
        assert not ev(d).is_zero()
        vals[5]=ev(n)/ev(d)
        for i,j in ((1,0),(7,6),(8,8),(2,4)):
            vals[j]=K.zero()
            slope=ev(source[i].derivative(j))
            assert not slope.is_zero()
            vals[j]=-ev(source[i])/slope
        select=(0,1,2,3,4,7,8,9)
        assert all(ev(source[i]).is_zero() for i in select)
        assert all(not ev(source[i]).is_zero() for i in (5,6))
        variables=(0,1,4,5,6,8,9,10)
        M=[[ev(source[i].derivative(j)) for j in variables] for i in select]
        for i in range(8):
            pivot=next(j for j in range(i,8) if not M[j][i].is_zero())
            M[i],M[pivot]=M[pivot],M[i]
            for j in range(i+1,8):
                mult=M[j][i]/M[i][i]
                for k in range(i+1,8):M[j][k]-=mult*M[i][k]
        v0=vals[0]-3*cc/2
        div=Z([vals[4],v0,cc,K(3),K(2),-K.one()/2,K.one()])
        assert all(not y.is_zero() for y in (kk,vals[5],(Z.gen()**16%div)[5]))
        degrees.append(factor.degree())
    assert sorted(degrees)==[1,1,1,2,3,3,4,28,43,112]
    print("198 simple legal geometric points; both unselected native rows are nonzero.")


if __name__=="__main__":
    verify()
