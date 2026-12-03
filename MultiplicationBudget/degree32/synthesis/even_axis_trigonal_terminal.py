"""Recover the 198 points and both terminal values over their actual finite fields."""
from flint import nmod_mpoly_ctx, nmod_poly, fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx
from even_axis_trigonal import rows
from even_axis_trigonal_infinity import plane_rows


def univariate(f,p):
    data = [0]*(int(f.degrees()[0])+1)
    for (i,j,k),c in f.to_dict().items():
        assert j==k==0
        data[i]=int(c)
    return nmod_poly(data,p)


def project(f,d,a,b,p):
    R=nmod_mpoly_ctx.get(("z","k","c"),p)
    def convert(h):
        data={}
        for m,q in h.to_dict().items():
            key=(m[9],m[10],m[1])
            value=int(q.numerator)*pow(int(q.denominator),-1,p)*pow(a,m[3],p)*pow(b,m[2],p)
            data[key]=(data.get(key,0)+value)%p
        return R.from_dict(data)
    F,B,G,den=map(convert,[*f,d])
    divisor=den**2*R.gen(0)**8
    ps=[]
    for i in (0,1,2):
        r=F.resultant(B+i*G,2)
        assert not r%divisor
        ps.append(r//divisor)
    resultant=[univariate(ps[0].resultant(r,1),p) for r in ps[1:]]
    common=resultant[0].gcd(resultant[1])
    # This is just a source of candidate s values; each point is checked below.
    distinct=common//common.gcd(common.derivative())
    clean=distinct//distinct.gcd(common.derivative())
    return clean,ps,[F,B,G]


def values_in_block(a,b,p,factor,ps,polys,src):
    K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,factor.coeffs()))),var="h")
    R=fq_default_poly_ctx(K)
    z=K.gen() if factor.degree()>1 else -K(int(factor[0]))
    def fiber(h,kk=None):
        j=1 if kk is None else 2
        co=[K.zero() for _ in range(int(h.degrees()[j])+1)]
        for (i,m,n),v in h.to_dict().items():
            if kk is None:
                assert n==0
                co[m]+=K(int(v))*z**i
            else:
                co[n]+=K(int(v))*z**i*kk**m
        return R(co)
    gcd=fiber(ps[0]).gcd(fiber(ps[1])).gcd(fiber(ps[2]))
    assert gcd.degree()==1
    k=-gcd[0]/gcd[1]
    gcd=fiber(polys[0],k).gcd(fiber(polys[1],k)).gcd(fiber(polys[2],k))
    assert gcd.degree()==1
    c=-gcd[0]/gcd[1]
    point={1:c,2:K(b),3:K(a),9:z-2*K(a)+K(3)/K(4),10:k}
    def evaluate(f):
        out=K.zero()
        for m,q in f.to_dict().items():
            value=K(int(q.numerator))/K(int(q.denominator))
            for i,n in enumerate(m):
                if n:
                    value*=point[i]**int(n)
            out+=value
        return out
    def solve(i,j):
        point[j]=K.zero()
        value=evaluate(src[i])
        pivot=evaluate(src[i].derivative(j))
        assert not pivot.is_zero()
        point[j]=-value/pivot
    # At these two specializations the original low conic solves E with
    # the physical l eliminated. Recover from the two-by-two unit matrix.
    solve(1,0)
    for j in (5,6,8):
        point[j]=K.zero()
    eq=[src[7],src[9]-5*src[8]/2]
    x,y=[[evaluate(h.derivative(j)) for j in (5,6)] for h in eq]
    c0,c1=[-evaluate(h) for h in eq]
    dd=x[0]*y[1]-x[1]*y[0]
    assert not dd.is_zero()
    point[5]=(c0*y[1]-x[1]*c1)/dd
    point[6]=(x[0]*c1-c0*y[0])/dd
    solve(8,8)
    solve(2,4)
    ix=(0,1,2,3,4,7,8,9)
    assert all(evaluate(src[i]).is_zero() for i in ix)
    jac=[[evaluate(src[i].derivative(j)) for j in (0,1,4,5,6,8,9,10)] for i in ix]
    for j in range(8):
        pivot=next(i for i in range(j,8) if not jac[i][j].is_zero())
        jac[j],jac[pivot]=jac[pivot],jac[j]
        for i in range(j+1,8):
            factor0=jac[i][j]/jac[j][j]
            for h in range(j+1,8):
                jac[i][h]-=factor0*jac[j][h]
    v=point[0]-3*c/2
    divisor=R([point[4],v,c,K(b),K(a),-K.one()/2,K.one()])
    assert not (R.gen()**16%divisor)[5].is_zero()
    assert not point[5].is_zero() and not z.is_zero()
    def characteristic(u):
        product=R.one()
        for _ in range(factor.degree()):
            product*=R.gen()-u
            u=u**p
        co=[]
        for v in product.coeffs():
            coeff=v.to_list()
            assert all(int(k)==0 for k in coeff[1:])
            co.append(int(coeff[0]) if coeff else 0)
        return nmod_poly(co,p)
    return [characteristic(evaluate(src[j])) for j in (5,6)]


def check_point(a,b,p,expected):
    fs,d=plane_rows()
    z,ps,polys=project(fs,d,a,b,p)
    _,_,src=rows()
    factors=z.factor()[1]
    assert z.degree()==198 and all(n==1 for _,n in factors)
    assert sorted(h.degree() for h,_ in factors)==expected
    norms=[nmod_poly([1],p) for _ in range(2)]
    for h,_ in factors:
        block=values_in_block(a,b,p,h,ps,polys,src)
        norms=[v*u for v,u in zip(norms,block)]
    return norms


def transverse():
    from flint import nmod_mat
    from even_axis_divisor import angular
    p=29
    sample=(25,13,28,26,18)
    C,D,_,e=angular(sample,p,lambda a:pow(int(a),-1,p),divisors=True)
    _,raw,_=rows()
    point={0:D[2],1:D[4],2:D[6],3:D[8],4:D[0],5:e,6:D[5],8:D[1],9:sample[0],10:C[0]}
    def ev(poly):
        total=0
        for mon,q in poly.to_dict().items():
            val=int(q.numerator)*pow(int(q.denominator),-1,p)
            for j,n in enumerate(mon):
                if n:
                    val*=pow(int(point[j]),n,p)
            total+=val
        return total%p
    def jac(ix,axes):
        return nmod_mat([[ev(raw[i].derivative(j)) for j in axes] for i in ix],p)
    assert all(ev(f)==0 for f in raw)
    ix=(0,1,2,3,4,7,8,9)
    axes=(0,1,4,5,6,8,9,10)
    high=jac(ix,axes)
    assert high.det()
    low=jac((5,6),(3,2))-jac((5,6),axes)*high.solve(jac(ix,(3,2)))
    print("Terminal Jacobian on (a,b) at the genuine angular point:",low.tolist(),int(low.det()))
    assert low.tolist()==[[28,26],[27,12]] and int(low.det())==11

def main():
    for a,b,expected in ((2,3,[1,1,4,38,61,93]),(3,2,[1,4,7,21,25,36,104])):
        norm=check_point(a,b,97,expected)
        assert all(x.gcd(x.derivative()).degree()==0 for x in norm)
        assert [int(x[0]) for x in norm] == ([37,78] if a==2 else [7,79])
    norms=check_point(3,18,29,[1,8,10,18,37,124])
    assert all(x[0]==0 and x.gcd(x.derivative()).degree()==0 for x in norms)
    assert [int(x.derivative()[0]) for x in norms]==[21,11]
    transverse()
    print("Opposite Frobenius signs at the same good prime. Geometric group S198.")


if __name__=="__main__":
    main()
