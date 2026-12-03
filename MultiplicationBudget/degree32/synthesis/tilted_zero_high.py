"""First five odd rows on the quartic of zero tenth residual."""
from flint import fmpq,nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from even_axis_first import first
from even_axis_trigonal import rows as physical_rows
from tilted_ninth import fifth


def system():
    R,F,G,minor,M=first()
    a,b,c,v,t=R.gens()
    K,F0=fifth(R,t,v,c,b,a)
    assert F==F0
    C=F.resultant(K,4)
    H=K.resultant(G,4)
    return R,F,K,G,minor,M,C,H


def specialized(F,K,G,aa,bb):
    f,k,g=[h.subs({0:aa,1:bb}) for h in (F,K,G)]
    curve=f.resultant(k,4)
    high_k=k.resultant(g,4)
    high_f=f.resultant(g,4)
    rk=curve.resultant(high_k,3)
    rf=curve.resultant(high_f,3)
    return curve,high_k,high_f,rk,rf


def modpoly(h,p):
    out=[0]*(int(h.degrees()[2])+1)
    for m,q in h.to_dict().items():
        assert all(x==0 for j,x in enumerate(m) if j!=2)
        out[m[2]]=int(q.numerator)*pow(int(q.denominator),-1,p)%p
    return nmod_poly(out,p)


def verify_field(R,F,K,G,minor,M,C,H,P):
    p=457
    mod=modpoly(P,p)
    mod*=pow(int(mod.leading_coefficient()),-1,p)
    field=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in mod.coeffs()]),var="w")
    line=fq_default_poly_ctx(field)
    point=[field(2),field(3),field.gen(),None,None]
    def polynomial(f,j,coords):
        values=[field.zero() for _ in range(max(0,f.degrees()[j])+1)]
        for m,q in f.to_dict().items():
            value=field(int(q.numerator))/field(int(q.denominator))
            for i,n in enumerate(m):
                if i!=j and n:
                    value*=coords[i]**int(n)
            values[m[j]]+=value
        return line(values)
    elem=polynomial(C,3,point).gcd(polynomial(H,3,point))
    assert elem.degree()==1
    point[3]=-elem[0]/elem[1]
    k=polynomial(K,4,point)
    f=polynomial(F,4,point)
    assert k.degree()==f.degree()==1 and k.gcd(f).degree()==1
    point[4]=-k[0]/k[1]
    def at(h):
        return polynomial(h,4,point)(point[4])
    assert at(G).is_zero() and not at(minor).is_zero()
    mat=[[at(h) for h in rr] for rr in M]
    for i in range(4):
        pivot=next(j for j in range(i,4) if not mat[j][i].is_zero())
        mat[i],mat[pivot]=mat[pivot],mat[i]
        mat[i]=[u/mat[i][i] for u in mat[i]]
        for j in range(5):
            if j!=i:
                mat[j]=[x-mat[j][i]*y for x,y in zip(mat[j],mat[i])]
    assert all(q.is_zero() for q in mat[4])
    e,l2,l1,l0=[-mat[j][4] for j in range(4)]
    aa,bb,cc,vv,tt=point
    s=-((bb/4+3*aa/4-field.one()/16)*e-3*bb+11*aa-field(19)/4-3*l2-2*l1)/10
    native=[vv,cc,bb,aa,tt,e,l2,field.zero(),l0,s,field.zero(),field.zero()]
    _,rows,_=physical_rows()
    kk=polynomial(rows[1],10,native)
    assert kk.degree()==1
    native[10]=-kk[0]/kk[1]
    vals=[polynomial(r,11,native)[0] for r in rows]
    assert not e.is_zero() and not (aa+s/2-field(3)/8).is_zero()
    assert all(x.is_zero() for x in vals[:7]) and all(not x.is_zero() for x in vals[7:])
    assert [int(x.to_list()[0]) for x in vals[7:]]==[353,169,30]


def main():
    R,F,K,G,minor,M,C,H=system()
    a,b,c,v,t=R.gens()
    assert max(2*m[3]+m[2] for m in H.to_dict())==26
    for slope,budget in ((fmpq(-3,2),12),(fmpq(-1,6),15)):
        xs=list(R.gens()); xs[3]=v+slope*c
        assert H.compose(*xs).degrees()[2]==budget
    assert C.derivative(3).derivative(3).derivative(3)/6==6*b-6*a-R.constant(1)/4
    curve,h,g,rk,rf=specialized(F,K,G,2,3)
    assert rk.degrees()[2]==53 and rf.degrees()[2]==58
    P=rk.gcd(rf)
    assert P.degrees()[2]==43 and P.gcd(P.derivative(2)).is_constant()
    # Verify simple intersection in the high chart at all 43 special points.
    assert (rk//P).gcd(P).is_constant()
    for p,shape in ((457,[43]),(181,[1,2,5,35]),(101,[3,11,11,18])):
        z=modpoly(P,p)
        assert z.degree()==43 and z.gcd(z.derivative()).degree()==0
        assert sorted(f.degree() for f,n in z.factor()[1])==shape
    _,_,_,rk2,rf2=specialized(F,K,G,2,4)
    z=modpoly(rk2.gcd(rf2),101)
    assert z.degree()==43 and z.gcd(z.derivative()).degree()==0
    assert [h.degree() for h,n in z.factor()[1]]==[43]
    verify_field(R,F,K,G,minor,M,curve,h,P)
    # An everywhere-nonzero discriminant of t slopes is not needed:
    # generically F_t=K_t=0 fixes c,v and the original K is then nonzero.
    linear=K.derivative(4)
    s0={0:2,1:3}
    ft=F.derivative(4).subs(s0)
    kt=linear.subs(s0)
    vx=-kt.subs({3:0})/2
    xs=list(R.gens());xs[3]=vx
    ff=ft.compose(*xs)
    assert ff.degrees()[2]==1
    cc=(-ff.subs({2:0})/ff.derivative(2).leading_coefficient()).leading_coefficient()
    vv=vx.subs({2:cc}).leading_coefficient()
    assert K.subs({**s0,2:cc,3:vv,4:0})
    print("Zero-tenth high curve: 43 genuine sheets; its arithmetic and geometric groups are S43.")


if __name__=="__main__":
    main()
