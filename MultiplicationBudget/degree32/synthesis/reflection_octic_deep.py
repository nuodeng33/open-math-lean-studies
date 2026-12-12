"""Quartic pole, |c|>|t|^2. Exact identities, weights and tied labels."""
from reflection_octic_quartic import (
    a,b,f,g,x,t,u,c,s,r,y,w,n,m,p,q,j,i,k,l,labels,Et,Z,O,ctx,H,eta,
    E4,E5,E6,E7,E8,E9,E10,collect
)
from reflection_octic_alpha_pole import h0,h1
from reflection_octic_scales import weight
from reflection_octic_pencil import P1


def exact():
    assert E4.derivative(5)==-h0 and E4.derivative(7)==-eta/3
    assert E7.derivative(5).derivative(5)/2==-h1-6*(a*g+b*f)+eta/2
    assert E7.derivative(7)==(-h0-4*(a*r+b*s)+
                         (-a**2-a*y/4+25*y**2/192-m/3+2*O/3)*eta)
    assert E8.derivative(7).derivative(5)==-2*f
    assert E9.derivative(7).derivative(5)==-2*g
    assert E10.derivative(7).derivative(5)==-2*h1-6*(a*g+b*f)+2*eta/3
    assert Et[3].derivative(6)==h1+3*(a*g+b*f)-x*H/2
    for idx,lo in enumerate([E8,E9,E10],1):
        err=lo.derivative(7).subs({5:0})+Et[idx].subs({4:0,6:0})
        assert err.subs({8:0,9:0,20:0})==0
    # Get the degree-zero residuals in t after the forced cancellation n=-120ab.
    def residual(pp):
        return pp.compose(a,b,Z,Z,x,t,Z,c,Z,Z,y,w,-120*a*b,m,p,q,j,i,k,l,*labels)
    cubic=8*x**3+40*x**2+60*x+40
    assert residual(P1[1])==-a*cubic and residual(P1[2])==-b*cubic
    assert residual(P1[3])==10*a*b*cubic
    assert residual(P1[10]).derivative(5).derivative(5).derivative(5)/6==-48*a*b
    assert residual(P1[8]).derivative(5).derivative(5).derivative(5)/6==-8*a
    assert residual(P1[9]).derivative(5).derivative(5).derivative(5)/6==-8*b
    assert all(vv.degrees()[5]<=dd for vv,dd in zip([E4,E5,E6,E7,E8,E9,E10],[1,2,2,2,3,3,3]))
    print('Exact high/low cancellation and leading cubic verified.')


def parts(pp,second):
    groups={}
    for mm,cc in pp.to_dict().items():
        wt=weight(mm,second)
        if wt is None:continue
        assert not any(mm[kk] for kk in range(2,10))
        rr,ll,aa,bb=wt
        key=(int(rr+5*bb),int(ll+bb),int(aa-bb))
        groups.setdefault(key,{})[mm]=cc
    return {kk:ctx.from_dict(dd) for kk,dd in groups.items()}


def labels_check(second):
    phi=parts(h1+H,second)
    err=parts(h0-2*h1-H-2*f*g/3,second)
    # Each error term is a strictly smaller multiple of some phi weight.
    for key in err:
        assert any(all(ii>=jj for ii,jj in zip(key,v)) and key!=v for v in phi),key
    if not second:
        assert set(phi)=={(3,1,3),(5,1,2),(7,1,1),(9,1,0),(9,3,0),(11,1,-1),(11,3,-1),(15,3,-3)}
        assert phi[3,1,3]==5*a**3*w/2
        assert phi[11,1,-1]==b*(-35*y**3/128+7*y*m/8-q)
        assert phi[15,3,-3]==-20*b**3
        tied=sum((vv for kk,vv in phi.items() if kk[1]==1),Z)
        degree=4
    else:
        assert set(phi)=={(3,0,3),(5,1,2),(7,0,1),(7,2,1),(9,1,0),(9,3,0),(11,2,-1),(11,4,-1)}
        assert phi[3,0,3]==5*a**3*w/2
        assert phi[7,0,1]==a*(7*w*m/8-p)
        assert phi[11,2,-1]==b*(7*y*m/8-q)
        tied=phi[7,0,1]+phi[9,1,0]+phi[11,2,-1]
        degree=2
    # 120*a*tied at b=-n/(120*a) in the original unscaled coordinates.
    poly=120*a*tied-H*tied.derivative(1)
    assert not poly.derivative(1) and poly.derivative(16)==60*a
    assert poly.degrees()[0]==degree and poly.subs({0:0})
    assert not poly.derivative(16).derivative(16)
    print('Pencil',int(second)+1,'weight groups',len(phi),len(err),'tied degree',degree)


if __name__=='__main__':
    exact()
    labels_check(False)
    labels_check(True)
