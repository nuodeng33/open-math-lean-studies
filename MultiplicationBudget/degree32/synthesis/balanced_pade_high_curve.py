"""Finite high shapes of genuine monomial solutions, with finite half-difference."""
from flint import fmpq,nmod_mpoly_ctx,nmod_poly
from balanced_pade_boundary import boundary_equations,substitute_numerator,divide_units


def high_curve():
    C,allrows=boundary_equations()
    b,s,u,v,t=C.gens()
    w=allrows[:4]
    r=[substitute_numerator(C,f,3,-w[0].subs({3:0}),u/3) for f in w[1:]]
    den=r[0].derivative(4)
    assert den==-u**3/18
    p=[divide_units(substitute_numerator(C,f,4,-r[0].subs({4:0}),den),[b,u])
       for f in r[1:]]
    def lead(poly,i):
        d=poly.degrees()[i]
        return C.from_dict({e[:i]+(0,)+e[i+1:]:c for e,c in poly.to_dict().items() if e[i]==d})
    vq=divide_units(lead(p[0],0),[2*s+3])
    assert vq and not any(vq.degrees())
    sp=[f.subs({1:fmpq(-3,2)}) for f in p]
    assert sp[0].resultant(sp[1],0)
    vq=divide_units(lead(sp[1],0),[u])
    assert vq and not any(vq.degrees())
    pr=divide_units(p[0].resultant(p[1],0),[2*s+3,u])
    factors=pr.factor()[1]
    assert len(factors)==1 and factors[0][1]==1
    g=factors[0][0]
    assert g.degrees()==(0,22,16,0,0)
    return w,p,g


P=1009
def mod(c):
    return int(c.numerator)*pow(int(c.denominator),-1,P)%P


def at(f,x):
    out=0
    for e,c in f.to_dict().items():
        v=mod(c)
        for k,z in zip(e,x):v=v*pow(z,k,P)%P
        out=(out+v)%P
    return out


def low_rows(C,hi,low,inv2,inv3,special=False):
    """Use the monic quotient directly; odd x-coefficient products get a factor b."""
    b,s,u,v,t=hi
    a,y,z,e=low
    zero,one=C.constant(0),C.constant(1)
    def mult_cf(x,y,i,j):
        return x*y*(b if i%2 and j%2 else 1)
    def mul(f,g):
        return [sum((mult_cf(f[i],g[j-i],i,j-i) for i in range(len(f))
                    if 0<=j-i<len(g)),zero) for j in range(len(f)+len(g)-1)]
    def div(f,g):
        q=[];r=f[:];n=len(g)-1
        for i in reversed(range(len(f)-n)):
            w=r.pop();q.append(w)
            for j in range(n):r[i+j]-=mult_cf(w,g[j],i,j)
        return q[::-1],r
    def add(f,g,sign=1):
        return [(f[i] if i<len(f) else zero)+sign*(g[i] if i<len(g) else zero)
                for i in range(max(len(f),len(g)))]
    def series(c2,c1,cut):
        c={2:one,3:one,4:s,5:5*inv2,6:c2,7:c1,8:t};inv,W,T=[one],[one],[one]
        for j in range(1,cut+1):
            inv.append(-sum((mult_cf(x,inv[j-i],i,j-i) for i,x in c.items() if i<=j),zero))
            W.append((inv[j]-sum((mult_cf(W[i],W[j-i],i,j-i) for i in range(1,j)),zero))*inv2)
            T.append(W[j]-sum((mult_cf(x,T[j-i],i,j-i) for i,x in c.items() if i<=j),zero))
        return W,T
    _,tt=series(zero,zero,7)
    c2,c1=(tt[6]-u)*2*inv3,(tt[7]-v)*2*inv3
    W,T=series(c2,c1,17)
    c=[t,c1,c2,5*inv2,s,one,one,zero,one]
    m=W[:13][::-1]
    head=add([zero]*32+[one],mul(c,mul(m,m)),-1)
    if special:
        assert all(not W[i] for i in (13,14,15,17))
        assert all(not f for f in head[17:]) and not head[15]
    # Valid on the four gaps. Retaining only these coefficients also
    # produces unconditional identities in all remaining formal variables.
    head=head[:17]
    head[15]=zero
    half=[e,z-3*a*inv2,y-3*a*inv2,zero,a]
    _,rr=div(add(head,mul(c,mul(half,half))),add(m,half))
    return [rr[i]-(rr[8]*c[i] if i<=8 else zero) for i in (11,10,9,7,6,5,3)],T


def symbolic_top():
    from flint import fmpq_mpoly_ctx
    C=fmpq_mpoly_ctx.get(('b','s','u','v','t','a','y','z','e'))
    b,s,u,v,t,a,y,z,e=C.gens()
    rr,T=low_rows(C,[b,s,u,v,t],[a,y,z,e],C.constant(1)/2,C.constant(1)/3)
    h=[r.subs({5:0,6:0,7:0,8:0}) for r in rr]
    k0=3*s-15*C.constant(1)/4
    d0=-(T[9]+T[7]+T[6])+5*(u+v)/2
    assert rr[0]==h[0]+2*y*z
    assert rr[1]==h[1]+b*z*z+3*y*y/2-u*a*a+k0*a*y+2*y*e
    assert rr[2]==h[2]+3*y*y/2+2*y*z-v*a*a+k0*a*z+2*z*e
    assert rr[3]-rr[2]-rr[1]==h[3]-h[2]-h[1]+d0*a*a-2*a*(v*y+u*z)+(2*s-2)*y*z
    for r in rr[4:]:
        assert r.degrees()[5]<=3 and r.degrees()[8]<=1
        assert r.derivative(8).degrees()[5]<=1
    print("Universal 11,10,9,7 rows and the cubic tail bounds hold over Q.")


def sample_rows():
    C=nmod_mpoly_ctx.get(('a','y','z','e'),P)
    return low_rows(C,list(map(C.constant,[173,0,123,259,499])),C.gens(),
                    C.constant(pow(2,-1,P)),C.constant(pow(3,-1,P)),True)[0]

def main():
    symbolic_top()
    w,p,g=high_curve()
    head=(173,0,123,259,499)
    assert all(at(f,head)==0 for f in w+p)
    assert at(g,head)==0
    J=[[at(f.derivative(j),head) for j in (0,2)] for f in p]
    assert J==[[763,65],[990,466]] and (763*466-65*990)%P
    Z=nmod_mpoly_ctx.get(('s','u'),P)
    gp=Z.from_dict({(e[1],e[2]):mod(c) for e,c in g.to_dict().items()})
    assert gp.degrees()==(22,16)
    assert [(f.degrees(),e) for f,e in gp.factor()[1]]==[((22,16),1)]
    rows=sample_rows()
    C=nmod_mpoly_ctx.get(('a','y'),P);a,y=C.gens();one=C.constant(1)
    dc=[f.to_dict() for f in rows]
    const=lambda d:int(d.get((0,0,0,0),0))
    h=[const(f) for f in dc]
    assert rows[0]-rows[0].context().constant(h[0])==2*rows[0].context().gen(1)*rows[0].context().gen(2)
    d=-h[0]*pow(2,-1,P)%P
    assert d==745
    # Formula from rows 10,9,7; resultant of two quadratics in a,
    # after removing the universal y^2 factor.
    b,s,u,v,t=head
    f2=v*y**4-u*d*y**2
    f0=b*d**3+h[1]*d*y**2-(h[2]+d*pow(2,-1,P))*y**4-3*pow(2,-1,P)*y**6
    g2=((dc[3].get((2,0,0,0),0)-dc[1].get((2,0,0,0),0)-dc[2].get((2,0,0,0),0))%P)*y
    g1=-2*(v*y**2+u*d)
    g0=(h[3]-h[1]-h[2]+(2*s-2)*d)*y
    rho,remain=divmod((f2*g0-f0*g2)**2+f2*f0*g1**2,y**2)
    assert not remain and rho.degrees()==(0,12)
    assert rho.to_dict().get((0,0),0)
    def strip(poly):
        dd=poly.to_dict()
        jmin=min(k[1] for k in dd)
        return C.from_dict({(i,j-jmin):v for (i,j),v in dd.items()})
    def z_sub(row,deg):
        n=min(j-k for (i,j,k,l),v in row.items())
        dd={}
        for (i,j,k,l),v in row.items():
            if l==deg:dd[i,j-k-n]=(dd.get((i,j-k-n),0)+int(v)*pow(d,k,P))%P
        return C.from_dict(dd)
    e_top=z_sub(dc[1],1)
    e_num=-z_sub(dc[1],0)
    assert len(e_top)==1
    tests=[]
    for row in dc[4:]:
        assert max(k[3] for k in row)<=1
        test=strip(z_sub(row,0)*e_top+z_sub(row,1)*e_num)
        assert test.degrees()[0]==3
        tests.append(test)
    low=f2*a*a+f0
    assert low.degrees()[0]==2
    common=rho
    for test in tests:
        common=common.gcd(low.resultant(test,0))
    assert common==1
    print("One high curve of bidegree (22,16), no vertical high curves.")
    print("Sample p=1009: smooth rational head, d=745; two-sided degree-12 tail eliminant and low resultant gcd 1.")


if __name__=='__main__':
    main()
