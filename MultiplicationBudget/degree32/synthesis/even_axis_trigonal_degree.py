"""Smooth quartic, fifteen simple sheets, unit guards, and arithmetic permutations."""
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, nmod_mat
from even_axis_trigonal import model, to_univariate


def degree_fifteen(a,b,s):
    quartic,other,m,info=model(a,b,s)
    raw=quartic.resultant(other[0],1)
    assert not raw%(m**2)
    P=raw//m**2
    assert P.degrees()[10]==15
    return quartic,other,m,info,P


def factor_type(P,prime):
    p=to_univariate(P,10,prime)
    assert p.degree()==15 and p.gcd(p.derivative()).degree()==0
    return sorted(r.degree() for r,n in p.factor()[1] for _ in range(n))


def quartic_check(F,m):
    R=F.context()
    assert F.total_degree()==4
    resultant=F.resultant(F.derivative(1),1)
    assert not resultant%m
    discr=to_univariate(resultant//m,10,19)
    assert discr.degree()==10 and discr.gcd(discr.derivative()).degree()==0
    assert discr.gcd(to_univariate(m,10,19)).degree()==0
    # On the line at infinity the homogeneous quartic contains k=0 simply.
    top=R.from_dict({(0,)*10+(mon[1],0):coef for mon,coef in F.to_dict().items() if sum(mon)==4})
    cubic=to_univariate(top,10,19)
    assert cubic.degree()==3 and cubic.gcd(cubic.derivative()).degree()==0


def verify_angles(F,other,m,info,P):
    p=to_univariate(P,10,19)
    p=p*pow(int(p.leading_coefficient()),-1,19)
    K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(19)([int(x) for x in p.coeffs()]),var="k")
    KR=fq_default_poly_ctx(K)
    point={10:K.gen()}
    def read(f,axis):
        co=[K.zero() for _ in range(max(0,f.degrees()[axis])+1)]
        for mon,r in f.to_dict().items():
            v=K(int(r.numerator))/K(int(r.denominator))
            for j,n in enumerate(mon):
                if n and j!=axis:
                    v*=point[j]**int(n)
            co[mon[axis]]+=v
        return KR(co)
    g=read(F,1).gcd(read(other[0],1))
    assert g.degree()==1
    point[1]=-g[0]/g[1]
    v0,_,_,shift_t,bil,physical=info
    line=read(bil,5)
    assert line.degree()==1
    point[5]=-line[0]/line[1]
    def ev(poly):
        return read(poly,11)[0]
    assert ev(m)!=0
    c=point[1]
    true_v=ev(v0)-K(3)*c/K(2)
    D=KR([ev(shift_t),true_v,c,K(3),K(2),-K(1)/K(2),K(1)])
    n=-(KR.gen()**16%D)[5]
    assert point[5]!=0 and n!=0
    assert [ev(p).is_zero() for p in physical]==[True,True,True,True,False,False,False,True,True,True]
    labels=[ev(p) for p in physical[4:7]]
    for u in labels:
        assert u**(19**3)!=u and u**(19**5)!=u and u**(19**15)==u
    powers=[labels[0]**j for j in range(16)]
    def coord(u):
        x=[int(z) for z in u.to_list()]
        return x+[0]*(15-len(x))
    M=nmod_mat([coord(x) for x in powers[:-1]],19).transpose()
    coeff=M.solve(nmod_mat([coord(x) for x in [-powers[-1],*labels[1:]]],19).transpose())
    assert int(M.det())==11 and [int(coeff[0,j]) for j in range(3)]==[5,11,15]
    print("All 15 points are simple with the ordered angular guards. Power basis determinant 11 modulo 19.")


def main():
    F,G,m,info,P=degree_fifteen(2,3,1)
    assert info[3].derivative(5).derivative(1)%m == -F.context().constant(1)/32
    quartic_check(F,m)
    assert factor_type(P,11)==[1,14] and factor_type(P,19)==[15]
    assert factor_type(P,61)==[1,1,2,11]
    assert factor_type(degree_fifteen(2,3,0)[-1],19)==[1,14]
    verify_angles(F,G,m,info,P)
    print("Smooth plane quartic of genus 3; the first extra physical row has degree 15 and group S15.")


if __name__=="__main__":
    main()
