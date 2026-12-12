"""Second reflection with bounded even high slots. The s-pole graph."""
from flint import nmod_poly
from reflection_second_high import any_d,dd as d
from reflection_octic_quartic import (a,b,f,g,x,t,u,c,s,r,y,w,n,m,p,q,j,i,k,l,labels,Z,O,ctx,H,eta,collect,unbundle)

def jet(pp):
    return ctx.from_dict({mm:cc for mm,cc in pp.to_dict().items() if sum(mm[jj] for jj in (1,3,9,11,12,14,16,19,20,*range(21,41,2)))<=1})
E=[jet(pp) for pp in any_d()]
E[4:]=[unbundle(pp) for pp in E[4:]]
h0=E[0].subs({4:0})
h1=E[0].derivative(4).subs({4:0})
def sub(pp,**kw):
    args=list(ctx.gens())
    ids={n0:ii for ii,n0 in enumerate(ctx.names())}
    for key,val in kw.items():args[ids[key]]=val*O if isinstance(val,int) else val
    return pp.compose(*args)
def degree(mm):
    return sum(mm[jj] for jj in (0,2,10,12,15,16,18,20,*range(22,41,4),*range(23,41,4)))
def base(pp):
    return ctx.from_dict({mm:cc for mm,cc in pp.to_dict().items() if not degree(mm)})
def lin(pp):
    return ctx.from_dict({mm:cc for mm,cc in pp.to_dict().items() if degree(mm)==1})
A=E[1].subs({6:0,8:0})
B=E[2].subs({6:0,9:0})
C=E[3].subs({6:0,8:0,9:0})
K=E[7]+(4*b+w/12)*E[5]-y*E[6]/12
L=[vv-vv.derivative(7).derivative(8)*E[5]/2-vv.derivative(7).derivative(9)*E[6]/2 for vv in E[8:]]
# y1 input? projected unused, y2 unused: h=zeta, ell, use s slot.
ell=s
def blow(pp):
    bb=sub(pp,b=b-1,w=24)
    out={}
    for mm,cc in bb.to_dict().items():
        ml=mm[10]+mm[12]+mm[15]+mm[16]+mm[18]+sum(mm[22::4])+sum(mm[23::4])
        if mm[20]:
            raise RuntimeError('eta')
        exp=int(mm[0]+mm[2]+ml+2*(mm[1]+mm[3]+mm[4]+mm[9])-mm[8])
        out.setdefault(exp,{})
        key=mm[:8]+(ml,)+mm[9:]
        out[exp][key]=out[exp].get(key,0)+cc
    return {jj:ctx.from_dict(dic) for jj,dic in out.items() if any(dic.values())}
vv=E[:7]+[K]+L
ee=[blow(sub(v0,y0=x*H)) for v0 in vv]
P0=ee[2][0]
r0=[vv[min(vv)] for vv in ee]
r0[7]=ee[7][1]+ee[2][2]


def eliminate(r0,spc):
    def spec(pp):return pp.subs(spc)
    # Work at the stated specialization, retaining t as variable.
    rr=[spec(vv) for vv in r0]
    def eliminate0(idx,vr):
        co=rr[idx].derivative(vr)
        assert co.is_constant() and co
        for jj,vv in enumerate(rr):
            assert vv.degrees()[vr]<=1
            rr[jj]=vv-rr[idx]*vv.derivative(vr)/co if jj!=idx else vv
        rr[idx]=ctx.gen(vr)-rr[idx]/co
    eliminate0(4,9)
    eliminate0(9,3)
    eliminate0(6,1)
    eliminate0(5,7)
    eliminate0(8,2)
    eliminate0(1,4)
    v1=rr[0].derivative(0);v2=rr[0].derivative(8)
    m1=rr[10].derivative(0);m2=rr[10].derivative(8)
    dd=v1*m2-v2*m1
    L=rr[10].subs({0:0,8:0})
    assert rr[10]==L+a*m1+s*m2 and rr[0]==v1*a+v2*s
    def rep(pp):
        out=Z
        assert all(mm[0]+mm[8]<=2 for mm in pp.monoms())
        for mm,cc in pp.to_dict().items():
            ii,jj=mm[0],mm[8]
            out+=ctx.from_dict({(0,)+mm[1:8]+(0,)+mm[9:]:cc})*(v2*L)**ii*(-v1*L)**jj*dd**(2-ii-jj)
        return out
    hi=rep(rr[3]);lo=rep(rr[7])
    assert hi.degrees()[6]<=1 and lo.degrees()[6]<=1
    num=lo.subs({6:0})*hi.derivative(6)-hi.subs({6:0})*lo.derivative(6)
    return rr,hi,lo,num

def setup():
    assert E[0]==-H*x*x/6+h1*x+h0
    J=h1+3*(a*g+b*f)-eta/2
    assert E[1]==A+f*u-x*s and E[2]==B+g*u-x*r
    assert E[3]==C+u*sub(J,y0=x*H)+5*x*(a*r+b*s)
    assert L[2].derivative(8).derivative(8)==-2*J
    for vv in [A,C,h1,h0]:
        assert all(degree(mm)>=1 for mm in vv.monoms())
    assert E[4].derivative(9)==2*s
    assert E[5].derivative(7)==2*s and E[6].derivative(7)==2*r+(2*a-y/4)*eta/3
    assert E[5].derivative(8).derivative(8)/2==-3*a-y/8
    assert E[6].derivative(8).derivative(8)/2==-3*b-w/8
    assert E[5].degrees()[9]==0
    assert K.degrees()[8]==1 and K.derivative(7).derivative(8)==4*b+w/6
    assert K.derivative(7).derivative(9)==-4*a-y/6
    assert base(collect(E[6])[0,0,1,0])==0
    assert base(collect(E[4])[0,0,1,0])==0
    assert base(collect(L[1])[1,0,1,0])==0
    assert base(collect(L[1])[0,0,1,0])==0
    assert collect(K)[1,0,1,0]==-2*g
    assert P0.degrees()[24]==3 and P0.derivative(37)==1 and P0.derivative(24).derivative(24).derivative(24)==240
    cut={1:-1,3:0,11:24,9:0,8:0,7:0}
    assert base(K.derivative(8)).subs(cut)==-P0
    TF=base(L[0].derivative(8)).subs(cut)
    TJ=base(L[2].derivative(8)).subs(cut)
    assert TF.derivative(5).derivative(5)==-6 and TF.derivative(36)==-1
    assert TJ.derivative(5).derivative(5)==18 and TJ.derivative(33)==-1
    assert not (TF.derivative(33) or P0.derivative(36) or P0.derivative(33))
    v1=lin(h0).subs(cut)
    v2=lin(h1).subs(cut)
    assert not (v1.derivative(2) or v2.derivative(2))
    assert v1.derivative(0).derivative(19)==1 and v1.derivative(39)==1
    assert not (v2.derivative(19) or v2.derivative(39) or P0.derivative(39) or P0.derivative(16))
    assert v2.derivative(16)==O/2
    assert P0.derivative(19)==d-m
    for vv in [v1,v2]:
        assert not vv.derivative(37)
    assert r0[0].derivative(0)==v1.derivative(0)
    assert r0[8]==TF-f
    assert r0[10].derivative(0)==-v2.derivative(0)
    assert r0[10].subs({0:0,8:0})==TJ+3*f
    print('Exact leading coefficients and label pivots verified.')

def weighted():
    # Replace K by K + s E2
    rr=ee[:]
    comb={ii:ee[7].get(ii,Z)+ee[2].get(ii+1,Z) for ii in set(ee[7])|{jj-1 for jj in ee[2]}}
    rr[7]={ii:pp for ii,pp in comb.items() if pp}
    caps=(2,2,0,2,3,2,2,4,2,3,2)
    # use 1/s as the expansion variable. residual powers are bounded by caps + 2*(exponent-minimum)
    heads=[]
    for idx,terms in enumerate(rr):
        order=min(terms)
        res=Z
        degrees=[]
        for ii,pp in terms.items():
            dic={}
            for mm,cc in pp.to_dict().items():
                deg=sum(mm[jj]*vv for jj,vv in enumerate((2,2,2,3,2,1,0,2,2,3)))
                if ii==order and deg==caps[idx]:
                    dic[mm[:5]+(0,)+mm[6:]]=cc
                degrees.append(int(deg-2*(ii-order)))
            if ii==order:res=ctx.from_dict(dic)
        assert max(degrees)<=caps[idx],idx
        assert terms[order]==r0[idx]
        heads.append(res)
    # t infinite
    LA=r0[0]
    LB=9+3*f-heads[10]
    assert heads[0]==LA
    assert heads[6]==-3*b-LA
    assert heads[8]==-3-f
    assert heads[9]==-2*LB+16*f-g+8
    assert heads[7].subs({0:0,8:0,1:0})==8*f-2*g
    print('t-pole weight bounds and terminal contradictions checked.')
    for row,idx,val in [(4,9,2),(9,3,-1),(6,1,-3),(5,7,2),(8,2,-1),(1,4,-1)]:
        assert r0[row].derivative(idx)==val
    assert not (r0[7].derivative(0).derivative(0) or r0[7].derivative(1).derivative(1))
    assert r0[0]==a*r0[0].derivative(0)+s*r0[0].derivative(8)
    assert r0[10]==a*r0[10].derivative(0)+s*r0[10].derivative(8)+r0[10].subs({0:0,8:0})
    assert not (LA.derivative(5) or LB.derivative(5) or LB.derivative(2))
    assert r0[10].derivative(5).derivative(5)==18
    weights=(1,1,2,3,2,1,0,1,1,2)
    for ii,cap in enumerate([1,2,0,2,2,1,1,4,2,3,2]):
        for mm in r0[ii].monoms():
            assert sum(aa*bb for aa,bb in zip(mm[:10],weights))<=cap,ii
            assert mm[6]<=1
    print('Finite t: degree caps on both rows are 2 and 4.' )

def specialization():
    spc={jj:0 for jj in range(10,41)}
    spc.update({16:2,19:1,25:2,32:2,33:2,38:1,39:-1})
    assert not P0.subs(spc)
    _,_,_,nu=eliminate(r0,spc)
    assert nu==1344*t**6-168*t**5+916*t**4+2680*t**3+1606*t**2+744*t+832
    prime=29
    poly=nmod_poly([832,744,1606,2680,916,-168,1344],prime)
    T=nmod_poly([0,1],prime)
    def power(vv):
        return vv**prime % poly
    pp=T
    for ii in range(1,7):
        pp=power(pp)
        if ii in (2,3):
            assert (pp-T).gcd(poly)==1
    assert pp==T
    print('Degree-six specialization, irreducible modulo 29.')


if __name__=='__main__':
    setup()
    weighted()
    specialization()
