"""Exclude all odd-degree finite balanced q=0 monomial centers at the prime 8101.

Run python -B balanced_pade_terminal.py with python-flint. All candidate degrees
are explicit. No enumeration of the prime field or of an extension field is used.
"""
from collections import Counter
from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx, nmod_poly
from balanced_pade_terminal_model import PRIME, Data, prefix, residue
from balanced_pade_terminal_projection import projection
from balanced_pade_terminal_bridge import check_low_bridge


def field_for(f):
    modulus=fmpz_mod_poly_ctx(PRIME)([int(c) for c in f])
    return fq_default_ctx(modulus=modulus,fq_type="FQ_NMOD",check_modulus=False)


def coefficient_blocks(f):
    out={}
    for e,c in f.to_dict().items():
        out.setdefault(e[1],{})[e[2]]=int(c)
    result=[]
    for i in range(max(out)+1):
        d=out.get(i,{})
        result.append(nmod_poly([d.get(j,0) for j in range(max(d,default=-1)+1)],PRIME))
    return result


def evaluate(f,values,field,variable=None):
    used=set(values)
    if variable is not None:
        assert variable not in used
        used.add(variable)
    assert all(i in used or degree<=0 for i,degree in enumerate(f.degrees()))
    powers={}
    degree=f.degrees()[variable] if variable is not None else 0
    coeff=[field.zero() for _ in range(degree+1)]
    for e,c in f.to_dict().items():
        val=field(residue(c))
        for i,x in values.items():
            if e[i]:
                if (i,e[i]) not in powers: powers[i,e[i]]=x**e[i]
                val*=powers[i,e[i]]
        j=e[variable] if variable is not None else 0
        coeff[j]+=val
    return fq_default_poly_ctx(field)(coeff) if variable is not None else coeff[0]


def candidate_heads(data,G,out,norm):
    blocks=[coefficient_blocks(f) for f in (G,out)]
    squarefree=norm.factor_squarefree()[1]
    assert sorted((f.degree(),k) for f,k in squarefree)==[
        (1,26496),(2,549),(2,933),(16,510),(22,36),(74,15),(92,3),(114,9),(131,6),(1820,1)]
    odd_degrees={26496:[1],549:[],933:[],510:[],36:[1,3,5,7],
                 15:[3,3,13,55],3:[1,5,11,43],9:[3,3,5,5,5,25],
                 6:[3,11,57],1:[1,1,5,5,23,1389]}
    s_count=0
    for block,m in squarefree:
        factors=block.factor()[1]
        assert sorted(sf.degree() for sf,_ in factors if sf.degree()%2)==odd_degrees[m]
        for sf,_ in factors:
            if sf.degree()%2==0: continue
            s_count+=1
            sf_field=field_for(sf)
            poly=fq_default_poly_ctx(sf_field)
            g,p=[poly([sf_field([int(c) for c in (f%sf)]) for f in cs]) for cs in blocks]
            assert g.degree()==16
            common=g.gcd(p)
            assert not common.is_zero()
            for uf,_ in common.factor()[1] if common.degree()>1 else [(common,1)]:
                if uf.degree()<=0 or uf.degree()%2==0: continue
                field=sf_field
                sv=field.gen()
                if uf.degree()==1:
                    uv=-uf[0]/uf[1]
                else:
                    assert sf.degree()==1
                    field=field_for(nmod_poly([int(c) for c in uf.coeffs()],PRIME))
                    sv=field(int(-sf[0]/sf[1]))
                    uv=field.gen()
                assert uv!=0
                val={1:sv,2:uv}
                bpoly=evaluate(data.high[0],val,field,0).gcd(evaluate(data.high[1],val,field,0))
                # A zero gcd means both equations vanished as polynomials.
                # That would leave every b possible, so fail rather than skip it.
                assert not bpoly.is_zero()
                for bf,_ in bpoly.factor()[1] if bpoly.degree()>1 else [(bpoly,1)]:
                    if bf.degree()<=0 or bf.degree()%2==0: continue
                    assert bf.degree()==1
                    bv=-bf[0]/bf[1]
                    val[0]=bv
                    vv=evaluate(data.vnum,val,field)/uv
                    tv=evaluate(data.tnum,val,field)/uv**3
                    yield m,sf.degree(),uf.degree(),field,[bv,sv,uv,vv,tv]
    assert s_count==28


def check_projective(field,head):
    b,s,u,v,t=head
    class Constants:
        def constant(self,k):
            return field(k)
    h,M,J,base,d,D,H,gaps=prefix(Constants(),head)
    assert all(c==0 for c in gaps)
    pol=fq_default_poly_ctx(field)
    x,one,zero=pol.gen(),pol.one(),pol.zero()
    half=field.one()/2
    def cast(z):
        return z if isinstance(z,type(x)) else pol([z])

    def low(a,y,z,den=1,X=1):
        # y,z are numerators over den. All outputs get the same den^3.
        a,y,z,den,X=map(cast,(a,y,z,den,X))
        a,X=a*den,X*den
        S4=X**2*base[4]+a**2
        S2=X**2*base[2]-a**2*(3*half)+2*a*y
        S1=X**2*base[1]-a**2*(3*half)+2*a*z
        even=[S4*M[0][i]+S2*M[1][i]+S1*M[2][i]-X**2*J[i] for i in (1,2,3)]
        odd=[a*S2+(y-a*(5*half))*S4,a*S1+(z-a*(5*half))*S4,
             (z-a*(3*half))*S2+(y-a*(3*half))*S1-a*S4*(5*half)]
        rows=[X*f+g for f,g in zip(even,odd)]
        return [rows[i]*u-rows[0]*M[3][i+1] for i in (1,2)]

    def common(*rows):
        g=zero
        for r in rows: g=g.gcd(cast(r))
        return g

    # At X=0 the yz row gives yz=0. Check the three projective charts.
    assert common(D*x*x-2*v*x,3*half-v*x*x,*low(x,one,zero,X=0)).degree()==0
    assert common(D*x*x-2*u*x,b-u*x*x,*low(x,zero,one,X=0)).degree()==0
    assert any(q!=0 for q in [D,*[f[0] for f in low(one,zero,zero,X=0)]])

    def chart(f2,f0,g2,g1,g0,y,z,den):
        # Eliminate a quadratic f2*a^2+f0 against one quadratic and two cubics.
        f2,f0,g2,g1,g0=map(cast,(f2,f0,g2,g1,g0))
        tests=[(f2*g0-f0*g2)**2+f2*f0*g1**2]
        samples=[low(pol([i]),y,z,den) for i in range(4)]
        for j in range(2):
            c0,e1,e2,e3=[row[j] for row in samples]
            c3=(e3-3*e2+3*e1-c0)*(field.one()/6)
            c2=(e2-2*e1+c0)*half-3*c3
            c1=e1-c0-c2-c3
            tests.append(f2*(c0*f2-c2*f0)**2+f0*(c1*f2-c3*f0)**2)
        g=common(*tests)
        while g.degree()>=0 and g[0]==0: g=g//x
        assert g.degree()==0

    if d!=0:
        w=x*x
        chart(w*(v*w-u*d),b*d**3+h[1]*d*w-(h[2]+d*half)*w**2-3*half*w**3,
              x*D,-2*(v*w+u*d),x*H,w,cast(d),x)
    else:
        chart(-v,h[2]+3*half*x**2,D,-2*v*x,H,x,zero,one)
        chart(-u,h[1]+b*x**2,D,-2*u*x,H,zero,x,one)
        assert common(D*x*x+H,*low(x,zero,zero)).degree()==0
    return d==0


def main():
    check_low_bridge()
    data=Data()
    data.check_vertical_section()
    data.check_local_chart()
    print("Degree-16 vertical guard and three 8101-adic edges passed.",flush=True)
    G,out,norm=projection(data)
    print("Modular Bezout projection degree is 43430.",flush=True)
    counts=Counter()
    max_degree=0
    for m,ds,du,field,head in candidate_heads(data,G,out,norm):
        d_zero=check_projective(field,head)
        counts[m,d_zero]+=1
        max_degree=max(max_degree,ds*du)
    assert counts=={(26496,False):2,(36,False):4,(15,True):4,(3,False):4,
                    (9,False):6,(6,False):2,(1,False):6} and max_degree==1389
    print("28 high heads, four with d=0. All projective low fibers are empty.")
    print("Every balanced q=0 contribution has even e*f.")


if __name__=="__main__":
    main()
