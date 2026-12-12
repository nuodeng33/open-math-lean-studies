"""Both pencils with a quartic pole. Exact monomial checks before taking residues."""
from reflection_octic_pencil import (a,b,f,g,x,t,u,c,s,r,y,w,n,m,p,q,j,i,k,l,labels,Et,Z,O,ctx)
from reflection_octic_alpha_pole import H,coeff
from reflection_octic_constant_pole import columns,rows11

# eta is the independent odd slot x*H
eta=labels[0]
def unbundle(pp):
    return sum((coeff(pp,ii)/(H**ii)*eta**ii for ii in range(int(pp.degrees()[4])+1)),Z)
ee=[unbundle(pp) for pp in Et[4:]]
for vv in ee:assert vv.degrees()[7]<=1
E4,E5,E6,E7,E8,E9,E10=ee
def strip(pp):
    return pp-pp.derivative(7).derivative(8)*E5/2-pp.derivative(7).derivative(9)*E6/2
L=ee[:4]+[strip(pp) for pp in ee[4:]]
def collect(pp,idxs=(5,7,8,9)):
    dic={}
    for mm,cc in pp.to_dict().items():
        key=tuple(int(mm[idx]) for idx in idxs)
        if key not in dic:dic[key]={}
        m0=tuple(ii if jj not in idxs else 0 for jj,ii in enumerate(mm))
        dic[key][m0]=cc
    return {kk:ctx.from_dict(vv) for kk,vv in dic.items()}

def preliminary():
    for pp in ee:
        assert not pp.derivative(6) and pp.degrees()[7]<=1
    K=E7+(4*b+w/12)*E5-y*E6/12
    assert E4.derivative(9)==2*s
    assert E5.derivative(7)==2*s
    assert E6.derivative(7)==2*r+(2*a-y/4)*eta/3
    assert E6.derivative(9).derivative(8)==-4*a+y/2
    assert E6.degrees()[9]==1
    assert E4.derivative(7)==-eta/3
    oddidx=(1,3,9,11,12,14,16,19,20,*range(21,41,2))
    for pp,parity in zip([*L,K],[1,0,1,1,0,1,1,1]):
        for mm in pp.monoms():
            assert sum(mm[ii] for ii in oddidx)%2==parity
    def leading(pp):
        return ctx.from_dict({mm:cc for mm,cc in pp.to_dict().items()
                           if not any(mm[ii] for ii in (0,2,10,*range(12,41)))
                           and mm[1]+mm[3]+mm[11]<=1})
    def check(pp,lead,allowed):
        rest=collect(pp-lead)
        assert set(rest)<=set(allowed),set(rest)-set(allowed)
    const,T,C,S,R=(0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)
    TR,TS,SR,RR,TT=(1,0,0,1),(1,0,1,0),(0,0,1,1),(0,0,0,2),(2,0,0,0)
    check(E4,2*s*r-c*eta/3,[T,S,const])
    check(E5,2*c*s-3*(a+y/24)*s**2-f*t**2+r**2,[T,S,R,const])
    check(E6,2*c*r-3*(b+w/24)*s**2-g*t**2+(-4*a+y/2)*s*r,[T,S,R,C,const])
    check(K,4*c*((b+w/24)*s-(a+y/24)*r)-2*t*(g*s+f*r),[T,S,R,C,const,TT,SR,RR])
    assert not leading(collect(E4)[S]) and not leading(collect(E6)[S])
    assert leading(collect(K)[S])==48*b+w/3-2*g
    check(L[4],-8*a*t**3-3*s*t**2-2*f*c*t-f*s**2,[const,T,S,R,C,TT,TS,TR,SR])
    check(L[5],-8*b*t**3-3*r*t**2-2*g*c*t-g*s**2,[const,T,S,R,C,TT,TS,TR,SR])
    assert not leading(collect(L[5])[TS])
    assert not leading(collect(E6)[C])
    print('Seven low rows: parity, exact powers and shifted coefficient bounds.')


def caps(vv,weights):
    deg=max(sum(mm[ii]*jj for ii,jj in zip([5,7,8,9],weights)) for mm in vv.monoms())
    return deg
def extract(vv,weights,degree):
    assert caps(vv,weights)<=degree
    return ctx.from_dict({mm[:5]+(0,)+mm[6:]:cc for mm,cc in vv.to_dict().items() if sum(mm[ii]*jj for ii,jj in zip([5,7,8,9],weights))==degree})
def head(J,weights,degs):
    hh=rows11(J)
    top=[extract(pp,weights,jj) for pp,jj in zip(hh[4:],degs)]
    return top

def prove_heads():
    degrees=[2]*4+[3]*3
    # Group I, III; intermediate range also uses the interpolation of
    # the two bounds. For larger c each low row is affine in c.
    for pp,deg in zip(Et[4:],degrees):
        for ww in [(1,1,1,1),(1,2,0,0)]:
            assert caps(pp,ww)<=deg
    for tag,J in zip(['P','Q'],columns()):
        P,Q=(m,Z) if tag=='P' else (Z,m)
        T=20*b**3*P+b*Q
        full=rows11(J)
        assert full[0]==-H*(x*x+6*x+6)/6+2*f*g/3-(x+2)*T
        eta0=x*H
        ll=head(J,(1,1,1,1),degrees)
        assert ll==[2*s*r,-f+2*c*s+r**2*P,-g+2*c*r,
                    eta0/2+H-6*a*g-4*a*c*r-6*b*f-4*b*c*s+T-2*b*r**2*P-2*f*r-2*g*s-4*s*r,
                    -8*a-3*s,-8*b-3*r,-8*a*b-9*a*r-9*b*s-4*s*r+n/3]
        bb=head(J,(1,2,0,0),degrees)
        assert bb==[-eta0*c/3,-f+2*c*s,-g+2*c*r,
                    H+eta0/2-6*(a*g+b*f)+T+c*(H+2*eta0/3-4*(a*r+b*s)-2*f*g/3+2*T),
                    -8*a-2*c*f,-8*b-2*c*g,
                    -8*a*b+n/3+c*(2*H+2*eta0/3-6*(a*g+b*f)+2*T)]
        sub={1:1,2:0,3:24,4:0,13:0}
        assert full[2].subs(sub)==-40+24*(u+2)
        hh=full[3].compose(a,O,24*a,24*O,Z,t,u,c,s,r,y,w,264*a,Z,p,q,j,i,k,l,*labels)
        assert hh==600*a-120*a*u+48*a*(3*u-34)+2*576*a+(-u+5*O/3)*(264*a)
        assert hh.compose(a,b,f,g,x,t,-O/3,c,s,r,y,w,n,m,p,q,j,i,k,l,*labels)==640*a
    print('Small and unit heads checked from both forcing columns, last residual 640*a.')


if __name__=='__main__':
    preliminary()
    prove_heads()
