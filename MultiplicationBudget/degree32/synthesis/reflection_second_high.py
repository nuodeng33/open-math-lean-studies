"""Second pencil, large even high coefficients. Reuse of the monomial and tangent tests."""
import reflection_octic_middle as mid
from reflection_octic_pencil import (
    labels,Et,Y,Z,O,ctx,a,b,y,w,f,g,x,t,u,c,s,r
)
from reflection_octic_quartic import unbundle
from reflection_free_rows import rows
dd=labels[4]
def any_d():
    assert all(not pp.degrees()[24] for pp in Et)
    ww=(2,3,6,7,4,8,8,12,10,11,2,3,5,4,7,6,9,8,10,11)+tuple(range(32,11,-1))
    def hom(pp,deg):
        dic={}
        for mm,cc in pp.to_dict().items():
            extra=deg-sum(ii*jj for ii,jj in zip(mm,ww,strict=True))
            assert extra>=0 and extra%4==0
            dic[mm[:24]+(extra//4,)+mm[25:]]=cc
        return ctx.from_dict(dic)
    # Use the spare variable y4 for the normalized octic slot.
    Y0=Y[:]
    Y0[4]=Z
    D,C,es=rows(Y0,a+3*y/8,b+3*w/8,dd,f,g,x,t,u,c,s,r)
    for idx,ii,jj,co in [(3,1,2,1),(7,5,6,2),(10,8,9,1)]:
        es[idx]-=co*(w*es[ii]+y*es[jj])/8
    for vv,v0,degree in zip(es,Et,[13,14,15,17,21,22,23,25,26,27,29]):
        assert vv==hom(v0,degree)
    return es
def check_mid():
    es=any_d()
    ww=(2,3,6,7,4,8,8,12,10,11,2,3,5,4,7,6,9,8,10,11,9)+tuple(range(31,11,-1))
    for vv,degree in zip(mid.scan(True),[13,14,15,17,21,22,23,25,26,27,29]):
        assert all(sum(ii*jj for ii,jj in zip(mm,ww,strict=True))==degree for mm in vv.monoms())
    print('All intermediate heads have maximal physical weight.')
    for vv in es[4:]:
        for jj in range(1,int(vv.degrees()[4])+1):
            assert not mid.coeff(vv,jj)%mid.H**jj
    print('H divisibility checked with variable octic.')

def lift_d():
    from reflection_octic_scales import weight
    ww=(2,3,6,7,4,8,8,12,10,11,2,3,5,4,7,6,9,8,10,11,9)+tuple(range(31,11,-1))
    LL=(4,1,1)
    AA=(2,0,1)
    BB=(7,1,0)
    seq=[0,2,1,3,4,6,5,7,9,8,10]
    for idx in seq:
        ii=seq[idx]
        pp=(Et[:4]+mid.ee)[idx]
        ia=int(idx not in (2,6,9))
        ib=int(idx not in (1,5,8))
        hh=int(idx>=4)*2+int(idx>=8)
        kM=[2,3,3,3,0,1,1,1,0,0,0][idx]
        if ii in (6,9,10):continue
        lim=2 if ii==1 else 1
        for mm,cc in pp.to_dict().items():
            fake=mm[:20]+(0,)+mm[21:]
            if mm[1]+mm[3]+mm[9]+mm[20]+sum(mm[jj] for jj in [11,12,14,16,19,*range(21,41,2)])>1:continue
            rr,ll,aa,bb=weight(fake,True)
            pa=hh-mm[5]-2*mm[7]
            qa=hh-mm[5]-mm[7]-mm[8]-mm[9]
            mu=kM+pa+qa-mm[2]-mm[3]-mm[4]-2*mm[6]-mm[8]-mm[9]-mm[20]
            A0=aa+mm[20]-ia
            B0=bb+mm[20]-ib
            rr,mu,kk=[int(d0+ll*l0+A0*w1+B0*w2) for d0,l0,w1,w2 in zip((rr,mu,0),LL,AA,BB)]
            deg=mu+kk+sum(int(mm[jj]) for jj in (0,1,4,6,20,3,9))
            if deg==lim and not rr:
                dmax=[13,14,15,17,21,22,23,25,26,27,29][idx]
                if sum(ii*jj for ii,jj in zip(mm,ww,strict=True))!=dmax:assert mu>0
    print('With F=1, all lower physical weights in the relevant chart contain M=o(K).')

def packet():
    import reflection_sixth_packet as cp
    rows=cp.initial(cp.E,cp.wt,[1,2,1,2,1,2,2,3,4,1,2],
        [(0,7),(4,6),(9,1),(2,0),(5,2),(6,9),(10,3),(7,8),(8,4)])
    blocked={10:0,11:0,15:0,17:0}
    assert rows[1].subs(blocked)==(5920*cp.e**2+480*cp.e*cp.w+9*cp.w**2)/360
    assert rows[3].subs(blocked)==(9200*cp.e**2+1120*cp.e*cp.w+33*cp.w**2)/600
    assert rows[15].subs({**blocked,5:0,13:0})==cp.m**2/10-cp.i/4
    assert all(not rows[11+idx].subs({**blocked,5:0,13:0,12:0,14:0,16:0,18:0,19:0})
               for idx in [0,1,2,3,4,6,7,8,9])
    print('The former sixth packet cannot survive the second reflection.')


def polar():
    import reflection_free_sixth_layers as z
    blocked={3:0,4:0,9:0,10:0,11:0,14:0,15:0,17:0}
    ret=[z.jet(pp,deg,z.weights).subs(blocked) for pp,deg in zip(z.P0,z.lower(4))]
    for idx,var in [(2,1),(3,0),(15,2)]:
        co=ret[idx].derivative(var)
        assert co.is_constant() and co
        ret=[z.sub(pp,var,z.ctx.gen(var)-ret[idx]/co) for pp in ret]
    assert not ret[13] and ret[9]==-4*z.m/405+z.p/81
    assert 7*ret[12]-30*ret[14]==-56*z.m**2/5+16*z.m*z.p-4*z.p**2+48*z.i/5-12*z.l
    print('Sixth polar centre: B7 loses its top term, but the two cross products force a nonzero label relation.')


if __name__=='__main__':
    check_mid()
    lift_d()
    packet()
    polar()
