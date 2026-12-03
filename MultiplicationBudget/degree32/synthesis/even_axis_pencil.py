"""Norm and signed first derivative of the final two angular rows on the 162-sheet algebra."""
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,nmod_poly,nmod_mat
from even_axis_quadric_section import compute


def sample(a,b,p):
    """Split only the proved 162-degree factor, then evaluate true terminal rows."""
    sup=None
    for j in range(5):
        ctx,h,r,cof,ft,num=compute(a,b,p,j)
        proj=h.resultant(r,1)
        sup=proj if sup is None else sup.gcd(proj)
    P=nmod_poly([int(sup.to_dict().get((i,0),0)) for i in range(sup.degrees()[0]+1)],p)
    factors=[g for g,m in P.factor()[1] if m==1]
    for prime in factors:
        field=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,prime))),
                             fq_type="FQ_NMOD", check_modulus=False)
        ring=fq_default_poly_ctx(field); y=ring.gen(); c=field.gen()
        aa,bb=field(a),field(b)
        def poly(f):
            ret=[field.zero()]*(f.degrees()[1]+1)
            for (i,j),val in f.to_dict().items():ret[j]+=field(int(val))*c**int(i)
            return ring(ret)
        q=poly(h).gcd(poly(r))
        assert q.degree()==1
        v=-q[0]/q[1]
        ev=lambda f:poly(f)(v)
        assert not ev(ft).is_zero() and not poly(h).derivative()(v).is_zero()
        t=ev(num)/ev(ft)
        E,L2,L1,L0,Z=list(map(ev,cof))
        assert not Z.is_zero() and not E.is_zero()
        E,L2,L1,L0=[x/Z for x in (E,L2,L1,L0)]
        ob=1+E/4;chi=(5*ob-E)/2
        S=-((bb/4+3*aa/4-field(1)/16)*E-3*bb+11*aa-field(19)/4-3*L2-2*L1)/10
        assert not (aa+S/2-field(3)/8).is_zero()
        G=2*(aa-bb)+5*S/2-field(11)/8
        D=y**6-y**5/2+aa*y**4+bb*y**3+c*y**2+v*y+t
        O=(E-ob)*y**4/2-ob*y**3/2+L2*y**2+L1*y+L0
        assert not ((y**16)%D)[5].is_zero()
        p0=y**16//D
        p1=(E*y**14-p0*O)//D
        def second(T,dc):
            C=y**4+y**3+S*y*y+G*y+T
            Co=ob*y*y+chi*y+dc
            d,r=divmod(p0,C)
            oo,rr=divmod(p1-Co*d,C)
            alpha=d[4]-D[4]
            return (oo-O-alpha*Co),r,rr
        dc=second(0,0)[0][2]
        _,x0,_=second(0,dc);_,x1,_=second(1,dc)
        T=-x0[3]/(x1[3]-x0[3])
        high,re,ro=second(T,dc)
        assert high.degree()<=0 and re[3].is_zero() and ro[3].is_zero()
        yield prime,field,ro[2],ro[1]


def minimal(value,field,p):
    # A monic minimal polynomial and its orbit length over the prime field.
    ring=fq_default_poly_ctx(field);x=ring.gen();f=ring.one()
    el=value
    for _ in range(field.degree()):
        f*=x-el
        el=el.frobenius()
        if el==value:break
    out=[]
    for v in f:
        pv=v.polynomial()
        assert pv.degree()<=0
        out.append(int(pv[0]) if not pv.is_zero() else 0)
    return nmod_poly(out,p)


def main():
    p=1009
    cols=[nmod_poly([1],p) for _ in range(3)]
    for prime,field,r,s in sample(2,3,p):
        for i,val in enumerate((r,s,r+s)):
            mp=minimal(val,field,p)
            assert prime.degree()%mp.degree()==0
            cols[i]*=mp**(prime.degree()//mp.degree())
    assert [(h.degree(),h.gcd(h.derivative()).degree(),int(h[0])) for h in cols]==[
        (162,0,730),(162,0,960),(162,0,217)]
    q=nmod_poly([1],p);f=nmod_poly([0],p);cmap=nmod_poly([0],p)
    for prime,field,r,s in sample(2,3,p):
        m=minimal(r,field,p);d=m.degree()
        assert d==prime.degree()
        vals=[(r**i).polynomial() for i in range(d)]
        mat=nmod_mat([[int(col[j]) for col in vals] for j in range(d)],p)
        rhs=nmod_mat([[int(s.polynomial()[j]),int(field.gen().polynomial()[j])] for j in range(d)],p)
        co=mat.solve(rhs)
        f0=nmod_poly([int(co[i,0]) for i in range(d)],p)
        c0=nmod_poly([int(co[i,1]) for i in range(d)],p)
        g,x,_=q.xgcd(m)
        assert g==1
        f=f+q*(((f0-f)*x)%m)
        cmap=cmap+q*(((c0-cmap)*x)%m)
        q*=m
    assert q==cols[0] and f.degree()<162 and cmap.degree()<162
    for prime,field,r,s in sample(2,3,p):
        ring=fq_default_poly_ctx(field)
        assert ring(list(map(int,f)))(r)==s
        assert ring(list(map(int,cmap)))(r)==field.gen()
    constants=(int(f[0]),int(cmap[0]))
    assert constants==(942,882)
    # The other test has two simple v values at the same rational c.
    # Check that the terminal operators still distinguish all sheets.
    p=17
    vals=[nmod_poly([1],p) for _ in range(3)]
    for prime,field,r,s in sample(12,6,p):
        for i,item in enumerate((r,s,r+s)):
            mp=minimal(item,field,p);vals[i]*=mp**(prime.degree()//mp.degree())
    assert all(f.degree()==160 for f in vals)
    from even_axis_divisor import reduce_four
    high=(12,6,4)
    vvals=(11,16)
    for v,low in zip(vvals,([14,14],[0,0])):
        values,guards,_,_=reduce_four((*high,v),p)
        assert all(guards) and values==[0,0]+low
        x=nmod_poly([0,1],p)
        for i,item in enumerate((low[0],low[1],sum(low))):
            vals[i]*=x-item
    assert all(f.degree()==162 and not f[0] and f.gcd(f.derivative()).degree()==0 for f in vals)
    assert [int(f.derivative()[0]) for f in vals]==[14,6,4]
    # Two unit Jacobians at c=4 imply two different true points even though
    # the univariate projection has the squared linear factor c-4 here.
    for v in vvals:
        point=[*high,v];f=reduce_four(point,p*p)[0];cols=[]
        for j in range(4):
            xx=point[:];xx[j]+=p
            g=reduce_four(xx,p*p)[0];cols.append([int((u-z)//p)%p for u,z in zip(g,f)])
        full=nmod_mat(list(map(list,zip(*cols))),p)
        block=lambda i,j:nmod_mat([[full[i+k,j+l] for l in range(2)] for k in range(2)],p)
        assert int(block(0,2).det())%p!=0
        if v==16:
            schur=block(2,0)-block(2,2)*block(0,2).inv()*block(0,0)
            assert schur==nmod_mat([[12,16],[10,14]],p) and int(schur.det())==8
    print("Each terminal row and their sum is a separating primitive element of the 162-sheet cover.")
    print("second row and c recovered as polynomials in the first terminal row: constants",constants)



if __name__=="__main__":
    main()
