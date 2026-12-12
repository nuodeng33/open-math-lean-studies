"""Joint physical quartic heads. Degree ten in epsilon and the physical scale."""
from functools import lru_cache
from a_joint_certificate import amplitude, heads
from a_shift_high import ctx, ee, twin, K, u, b, one, zero, S

D=10
degree=(2,3,3,3,5,5,5,5)


def weights():
    weights=[8,14,15,12,24,3,2]+list(range(16,1,-1))+list(range(29,16,-1))
    for ii,pp in enumerate(ee+[twin]):
        assert {sum(j*k for j,k in zip(mm,weights)) for mm in pp.monoms()}==[{29},{38},{39},{41},{65},{65},{67},{68}][ii]
        for mm in pp.monoms():
            if mm[0]<3:
                assert amplitude(mm)==degree[ii]
    print("Physical weights and absence of amplitude corrections through epsilon^2 checked.")


def short_axis():
    # After amplitude division use u=1, w=epsilon*w1, ell=epsilon*l1,
    # g=epsilon*g1 and R15=3*b. The M7 and M11 data have disappeared.
    hh=[]
    for i0,pp in enumerate(heads[:4]):
        wt=lambda mm:mm[0]+sum(mm[2:5])
        assert min(map(wt,pp.monoms()))==1
        lead=ctx.from_dict({mm:c for mm,c in pp.to_dict().items() if wt(mm)==1})
        args=list(ctx.gens())
        args[0],args[1],args[6],args[34]=one,one,one,3*b
        hh.append(lead.compose(*args))
    assert not hh[2]
    assert hh[1]==one+2*ctx.gen(4)
    assert hh[3].subs({4:-one.leading_coefficient()/2})==-15*b/2
    print("Last axis residual is -15*b/2.")


# The slot u now represents 1/b. A monomial is reduced by u*b=1.
def normal(vv):
    out={}
    for mm,val in vv.to_dict().items():
        h=min(mm[1],mm[5])
        key=(mm[0],mm[1]-h,*mm[2:5],mm[5]-h,*mm[6:])
        out[key]=out.get(key,0)+val
    return ctx.from_dict(out)


def hom(ii):
    out={}
    for mm,cc in (ee+[twin])[ii].to_dict().items():
        if amplitude(mm)>degree[ii]:
            continue
        d0=mm[0]+sum((23-j)*mm[j] for j in range(7,22))+sum((34-j)*mm[j] for j in range(22,34))
        if d0>D:
            continue
        # unknowns: u, w, G and r=R15/ell in normalized coordinates.
        ex=(d0,mm[1],mm[2],mm[4],sum(mm[22:]))
        xx=(mm[0],0,0,0,0,mm[5],0,*mm[7:34],0)
        out.setdefault(ex,{})[xx]=out.setdefault(ex,{}).get(xx,0)+cc
    return [(ex,ctx.from_dict(dic)) for ex,dic in out.items()]


def mainjet():
    eq=[hom(jj) for jj in range(8)]
    ar=[[vv]+[zero]*D for vv in (-2*one,-2*b,zero,4*b)]

    @lru_cache(None)
    def mul0(ex,d):
        if not any(ex):
            return zero if d else one
        jj=next(j0 for j0,t0 in enumerate(ex) if t0)
        low=tuple(h-int(t==jj) for t,h in enumerate(ex))
        return sum((ar[jj][i]*mul0(low,d-i) for i in range(d+1)),zero)

    def coeff(jj,dd):
        return normal(sum((v0*mul0(ex[1:],dd-ex[0]) for ex,v0 in eq[jj] if ex[0]<=dd),zero))

    assert not any(coeff(j,0) for j in range(8))
    for d0 in range(1,D+1):
        a0,a1,a2,a4=[coeff(jj,d0) for jj in [0,1,2,4]]
        g1=normal(-a4*u/4)
        u1=(a1-4*g1)/2
        w1=(a2-4*b*g1)/2
        ar[0][d0],ar[1][d0],ar[2][d0],ar[3][d0]=map(normal,[u1,w1,g1,-a0+4*b*u1+4*w1])
        mul0.cache_clear()
        assert not any(coeff(jj,d0) for jj in [0,1,2,4,5,6,7])
        if d0<D:
            assert not coeff(3,d0)
    residual=coeff(3,D)
    assert len(residual.to_dict())==115
    def power(jj):
        return ctx.from_dict({mm:c for mm,c in residual.to_dict().items() if mm[0]==jj})
    assert not power(0)
    assert power(10)==5720*b**9*K**10
    assert power(1)==K*(-S[7]+(S[9]*S[14]+S[10]*S[13]+S[11]*S[12])/2
                       -3*S[11]*S[14]**2/8-3*S[12]*S[13]*S[14]/4
                       -S[13]**3/8+5*S[13]*S[14]**3/16)
    print("Joint critical chart: zero through nine, 115 terms at ten; 5720*b^9 and the S7 pivot checked.")


if __name__=="__main__":
    weights()
    short_axis()
    mainjet()
