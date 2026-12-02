"""Close all remaining normalized base shapes except D0=z^3.

The coefficient matrix has six unconditional degree pivots. Only two
columns and the z²,z rows survive. All computations are over Q or an
explicit cubic number field; the pre-existing 258-degree chart is reused.
"""
from itertools import combinations
from flint import fmpq_poly
from quartic_scale_jet import base_model,coeff,determinant
from quartic_scale_image import field_check
from d1_nzero_jets import Rational as F


def reduce_model():
    ctx,M,base=base_model();z,c,p,r,d=ctx.gens()
    q=p+ctx.constant(1)/2
    columns=[[row[i] for row in M] for i in range(8)]
    def first(col):
        v=col[:];source=[ctx.constant(0)]*8
        for i,j in ((7,0),(6,1),(5,4),(3,6),(0,7)):
            factor=v[i]/columns[j][i];source[j]-=factor
            v=[a-factor*b for a,b in zip(v,columns[j])]
        return v,source
    extra,extra_source=first(columns[5])
    assert extra[4]==q
    extra_source[5]+=1
    kernel=[];tails=[]
    for i in (2,3):
        v,vec=first(columns[i]);vec[i]+=1
        top=v[4]
        v=[q*a-top*b for a,b in zip(v,extra)]
        vec=[q*a-top*b for a,b in zip(vec,extra_source)]
        assert all((sum((x*y for x,y in zip(M[j],vec)),ctx.constant(0))-v[j])==0 for j in range(8))
        assert not any(v[j] for j in (7,6,5,4,3,0))
        kernel.append(vec);tails.append((v[2],v[1]))
    assert [(15*v[0]-6*v[1])/4 for v in kernel]==[6*p*q,3*q]
    C4=p**4-6*p*p*r+4*p*d+3*r*r
    M18=(tails[0][1]-2*p*tails[1][1])/(-4)
    assert M18.degrees()[1]==0 and tails[1][1].derivative(1)==3*C4/2
    return ctx,M,base,kernel,tails,M18


def coefficients(mode):
    ctx,M,base,src,tail,F18=reduce_model()
    z,c,p,r,d=ctx.gens();F.ring=ctx
    change=list(ctx.gens())
    if mode=="cubic":
        change[3]=-p**3/2;change[4]=p**3*d
        H=2*p**3+3*p*p+4*p+4
        assert not F18.compose(*change)%H
        raw=tail[1][1].compose(*change)
        cval=F(-raw.subs({1:0}),raw.derivative(1))
        def val(f):
            g=f.compose(*change)
            return sum((F(coeff(ctx,g,1,j))*cval**j for j in range(int(g.degrees()[1])+1)),F(0))
        guards=[cval.q]
    elif mode in ("generic","r0"):
        change[3]=p**2*r if mode=="generic" else ctx.constant(0)
        change[4]=p**3*d
        raw=F18.compose(*change)
        dval=F(-raw.subs({4:0}),raw.derivative(4))
        def rd(f):
            w=f.compose(*change)
            return sum((F(coeff(ctx,w,4,j))*dval**j for j in range(int(w.degrees()[4])+1)),F(0))
        l0=tail[1][1];assert rd(l0.derivative(1))
        cval=-rd(l0.subs({1:0}))/rd(l0.derivative(1))
        def val(f):
            return sum((rd(coeff(ctx,f,1,j))*cval**j for j in range(int(f.degrees()[1])+1)),F(0))
        guards=[dval.q,cval.q,p]
    else:
        if mode=="pure":change[2:]=[ctx.constant(0)]*3
        elif mode=="p0r0":change[2]=ctx.constant(0);change[3]=ctx.constant(0)
        elif mode=="p0r3":
            change[2]=ctx.constant(0);change[3]=ctx.constant(3);change[1]=(15-2*d)/9
        else:raise ValueError(mode)
        def val(f):return F(f.compose(*change))
        guards=[] if mode=="pure" else [d]
    q=val(p+ctx.constant(1)/2);guards.append(q.p)
    a=[-(val(src[0][j])-2*val(p)*val(src[1][j]))/(2*q) for j in range(8)]
    u=[val(src[1][j])/(3*q) for j in range(8)]
    if mode!="cubic":
        assert not val(tail[0][1]) and not val(tail[1][1])
    ka=-(val(tail[0][0])-2*val(p)*val(tail[1][0]))/(2*q)
    ku=val(tail[1][0])/(3*q)
    return ctx,base,val,guards,q,a,u,ka,ku


def mixed_system(mode,rank):
    ctx,base,val,guards,q,da,du,ka,ku=coefficients(mode)
    z,c,p,r,d=ctx.gens();C,D,alpha,U,Bc,Bd=map(val,base)
    def bil(v,w):
        a=v[0]*z+v[1];b=w[0]*z+w[1]
        f=v[2]*z*z+v[3]*z+v[4];g=w[2]*z*z+w[3]*z+w[4]
        return (2*C*f*g+2*D*(a*g+b*f)+alpha*(2*D*a*b+2*C*(a*g+b*f))
                +D*(a*w[5]+b*v[5])+f*(b*U+C*w[5]+w[6])+g*(a*U+C*v[5]+v[6]))
    high=(5*Bc-z*Bd)/2;diff=q**2-ctx.constant(3)/4
    if rank==7:
        assert ka
        K=[b-ku/ka*a for a,b in zip(da,du)];J=[a/ka for a in da]
        forms=[(Bc+z*Bd)/3-z**6,high*K[0]**2+bil(K,K),high*K[0]*J[0]+bil(J,K)]
        extra=(diff,30*diff*K[0]**2+2,30*diff*K[0]*J[0])
        slots=(0,2,3);guards.append(ka.p)
    else:
        # The kernel coordinates are the octic z slope and T6/T5.
        assert not da[0]-1 and not du[0]
        forms=[(Bc+z*Bd)/3-z**6-diff*bil(du,du)/2,high+bil(da,da)-15*diff*bil(du,du),bil(da,du)]
        slots=range(5);extra=None
    def coef(f,i): return F(coeff(ctx,f.p,0,i),f.q)
    forms=[f-coef(f,5)*Bd/2 for f in forms]
    rows=[tuple(coef(f,i) for f in forms) for i in slots]
    if extra is not None:rows.append(extra)
    pols=[]
    for v,w,y in combinations(rows,3):
        a=v[0]*(w[1]*y[2]-w[2]*y[1])+v[1]*(w[2]*y[0]-w[0]*y[2])+v[2]*(w[0]*y[1]-w[1]*y[0])
        if a:pols.append(a.p)
    return ctx,pols,guards,(ka.p,ku.p),rows


def verify_generic():
    ctx,rows,guards,(u,v),_=mixed_system("generic",6)
    z,c,p,r,d=ctx.gens()
    # A possible rank-six point must first annihilate both remaining z² entries.
    res=u.resultant(v,2)

    factors=[3*r-1,3*r*r-2*r+1,3*r**3-6*r*r+9*r-4,
             12*r**6-48*r**5+95*r**4-104*r**3+78*r*r-36*r+7,
             3*r*r+6*r-7,4*r**3-3*r*r+2*r-1]
    assert all(any(not f%g for g in factors) for f,_ in res.factor()[1])
    x=fmpq_poly([0,1])
    for mod in (3*x-1,3*x**3-6*x*x+9*x-4,4*x**3-3*x*x+2*x-1):
        field_check([u,v]+rows,guards,mod)
    # The previous regular rank-seven proof uses two additional pivots:
    # here they are automatically units away from r=0 and ka=0.
    _,M,_,_,_,m18=reduce_model()
    S=list(ctx.gens());S[3]=p*p*r;S[4]=p**3*d
    w=m18.compose(*S);dv=F(-w.subs({4:0}),w.derivative(4))
    def rd(f):
        v=f.compose(*S)
        return sum((F(coeff(ctx,v,4,j))*dv**j for j in range(int(v.degrees()[4])+1)),F(0))
    T=rd(determinant(M).derivative(1))
    old=[row for i,row in enumerate(M) if i!=3]+[[ctx.constant(15)/4,-ctx.constant(3)/2]+[ctx.constant(0)]*6]
    den=rd(determinant(old))
    # This particular original pivot does not depend on the octic constant.
    assert den.p.degrees()[1]==0
    for f in (T.p,den.p):
        assert all(any(not g%h for g in guards+[p,r,u]) for h,_ in f.factor()[1])
    _,r0,gr0,_,_=mixed_system("r0",7)
    g=r0[0]
    for f in r0[1:]:g=g.gcd(f)
    assert g.is_constant()
    print("Nonzero p and regular d slope: ranks six and seven both have no odd contribution.")


def verify_cubic():
    ctx,rows,guards,(a,b),_=mixed_system("cubic",7)
    z,c,p,r,d=ctx.gens()
    x=fmpq_poly([0,1]);H=2*x**3+3*x*x+4*x+4
    pack=lambda f:ctx.from_dict({(0,0,k[4],k[2],0):v for k,v in f.to_dict().items()})
    field_check(list(map(pack,rows)),list(map(pack,guards)),H)
    # ka=ku=0 would be rank six, already impossible here.
    field_check(list(map(pack,(a,b))),list(map(pack,guards[:-1])),H)
    print("Singular d slope: conjugate coordinates force p=-2r; cubic-field univariate gcd closes both ranks.")


def verify_small():
    ctx,M,_,_,tail,m18=reduce_model();z,c,p,r,d=ctx.gens()
    assert m18.subs({2:0})==-r**2*(r-3)
    for mode in ("p0r0","p0r3"):
        ctx,rows,G,(a,b),_=mixed_system(mode,7)
        if mode=="p0r0":
            for ix,x in ((1,d),(4,c)):
                re=rows[0].resultant(rows[1],ix)
                for g in rows[2:]:
                    re=re.gcd(rows[0].resultant(g,ix))
                while not re.is_constant() and not re%x: re/=x
                assert re.is_constant()
        else:
            re=rows[0]
            for f in rows[1:]:re=re.gcd(f)
            assert re.is_constant()
        # No rank six away from d=0.
        common=a.gcd(b)
        for f,e in common.factor()[1]:assert any(not h%f for h in [d]+G)
    # For p=0,r=3,d=0, rank at least seven everywhere, yet every
    # maximal minor with the mu row is zero; the kernel cannot change T5.
    spec={2:0,3:3,4:0}
    rows=[[f.subs(spec) for f in row] for row in M]
    skip=[row for i,row in enumerate(rows) if i!=2]
    mm=[determinant([row[:i]+row[i+1:] for row in skip]) for i in range(8)]
    common=mm[0]
    for f in mm[1:]:common=common.gcd(f)
    assert common*3==3*c-5
    mu=[ctx.constant(15)/4,-ctx.constant(3)/2]+[ctx.constant(0)]*6
    assert not any(determinant(rows[:i]+rows[i+1:]+[mu]) for i in range(8))
    from flint import fmpq,fmpq_mat
    rank=fmpq_mat([[f.subs({1:fmpq(5,3)}).to_dict().get((0,0,0,0,0),0) for f in row] for row in rows]).rank()
    assert rank==7
    print("p=0: all d!=0 candidates and the r=3,d=0 fibre are excluded.")


def verify_last_centre():
    ctx,_,_,(a,b),rows=mixed_system("pure",6)
    z,c,*_=ctx.gens();assert not a and not b
    assert not any(rows[j][i] for j in (0,1,4) for i in range(3))
    # Coefficients in the order 1,X,Y; Z=1/4+15X/2.
    product=( (c-ctx.constant(5)/3)**2/4,
              16+15*(c-ctx.constant(5)/3)**2/2,4*(c-ctx.constant(5)/3) )
    assert all(not v+2*q for v,q in zip(rows[2],product))
    for v,q in zip(rows[3],(c/2,15*c,-4*c)):assert not v-q
    print("Residual monomial divisor: the leading x^2 and x coefficients of D have product zero.")


def main():
    ctx,mat,base,K,tail,E=reduce_model();z,c,p,r,d=ctx.gens()
    change=list(ctx.gens());change[3]=p*p*r;change[4]=p**3*d
    G=p**4-6*p*p*r+4*p*d+3*r*r
    pole=2*p**3+3*p*p+4*p+4;h=4*r**3-3*r*r+2*r-1
    e=E.compose(*change)
    # Slope zero forces the same cubic field for p and r.
    assert e.derivative(4)==p**4*pole
    assert not (e%pole)%h
    resultant=e.resultant(pole,2)
    assert resultant/resultant.leading_coefficient()==h**3/h.leading_coefficient()**3
    assert pole.subs({2:0}) and (2*(-2*r)**3+3*(-2*r)**2+4*(-2*r)+4)==-4*h
    # If the common c slope vanishes, the two remaining rows cannot both vanish.
    change[4]=p**3*(-1+6*r-3*r*r)/4
    assert not G.compose(*change)
    F=E.compose(*change);H=tail[1][1].compose(*change)
    aa=[f for f,_ in F.factor()[1] if f.degrees()[3]>0]
    bb=[f for f,_ in H.factor()[1] if f.degrees()[3]>0]
    assert len(aa)==1 and all(aa[0].gcd(f).is_constant() for f in bb)
    assert all(f in (p,p+ctx.constant(1)/2,2*p+1) or f.degrees()[3]>0 for vv in (F,H) for f,_ in vv.factor()[1])
    verify_generic();verify_cubic();verify_small();verify_last_centre()


if __name__=='__main__':main()
