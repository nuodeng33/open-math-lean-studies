"""Second reflection at finite even high slots and a quartic pole."""
from functools import lru_cache
from reflection_second_finite import (
    A,B,C,E,lin,fbase,lower,system,ctx,Z,O,
    a,b,f,g,x,t,u,c,s,r,y,w,n,m,p,q,j,i,k,l,labels,H,eta,h0,h1
)
from reflection_second_shift import d,L
from reflection_octic_quartic import caps,extract
from reflection_octic_scales import weight
import reflection_octic_middle as middle

A0,B0,C0=lin(A),fbase(B),lin(C)
V0,V1=lin(h0),lin(h1)
D=-8*a*b+n/3
Q1=q-7*y*m/8
Q2=p-7*w*m/8
pi,sg=middle.pi,middle.sg


def heads():
    rows=[]
    for ww in [(1,1,1,1),(1,2,0,0)]:
        for vv,deg in zip(E[4:],[2]*4+[3]*3):
            assert caps(vv,ww)<=deg
        rows.append([extract(pp,ww,deg) for pp,deg in zip(lower,[2]*4+[3]*3)])
    X=a*g+b*f
    assert rows[0]==[
        2*s*r,-f+2*c*s,-g+2*c*r,
        -V1-6*X+eta/2-4*c*(a*r+b*s)-2*(f*r+g*s)+(2*m-4*d)*s*r,
        -8*a-3*s,-8*b-3*r,D-9*(a*r+b*s)-4*s*r]
    assert rows[1]==[
        -c*eta/3,-f+2*c*s,-g+2*c*r,
        -V1-6*X+eta/2+c*(-V0-4*(a*r+b*s)+(2*d-m)*eta/3),
        -8*a-2*c*f,-8*b-2*c*g,D+c*(-2*V1-6*X+2*eta/3)]
    assert L[1].degrees()[9]==1 and L[1].derivative(9).derivative(7)==0
    assert L[1].derivative(9).derivative(5).derivative(5)==-6
    assert all(sum(mm[ii] for ii in (5,8,9))<=2 or not mm[9] or mm[5]==2 for mm in L[1].monoms())
    assert L[1].derivative(9).derivative(8).degrees()[5]<=0
    for jj,lo in enumerate(E[7:]):
        high=E[jj].subs({4:0,6:0})
        err=lo.derivative(7).subs({5:0})+high
        assert not err.subs({8:0,9:0,20:0})
    assert E[4].derivative(5)==-h0
    assert E[7].derivative(5).derivative(5)/2==-h1-6*X+eta/2
    assert [vv.derivative(7).derivative(5) for vv in E[8:]]==[-2*f,-2*g,-2*h1-6*X+2*eta/3]
    assert E[3].derivative(6)==h1+3*X-x*H/2
    assert E[7].derivative(7).subs({8:0,9:0,20:0})==-h0
    assert E[4].derivative(7)==-eta/3
    print('Quartic limits and deep-constant cancellations verified.')


def dimension():
    # u below is a scalar multiplier
    rows=[H,V1,V0,A0+8*a*u,B0+8*b*u,C0-D*u]
    piv=[(0,12),(1,16),(2,39),(3,38),(4,37),(5,35)]
    system(rows,{},piv)
    system(rows,{},piv[1:])
    system([H,V1,V0,C0-3*(a*B0+b*A0)],{2:0,3:0,4:0},piv[:3]+[(3,35)])
    unit=[n-264*a*b,V1+8*(a*g+b*f),V0,A0+u*f,B0+u*g,C0+u*(V1+3*(a*g+b*f))]
    system(unit,{4:0},piv)
    from reflection_second_constant import sub0
    solo=[pp.subs(sub0(False,True)) for pp in rows]
    assert solo[1]==(45*m-120*d)*a*b-a*Q2
    assert V1.subs(sub0(True,False))==(45*m-120*d)*a*b-b*Q1
    system(solo,{0:1,2:0,3:0,4:0},[(1,14),(2,19),(3,40),(4,37)])
    neither=[pp.subs(sub0(False,False)) for pp in rows]
    rem=system(neither,{0:1,1:1,2:0,3:0},[(1,24)])
    assert rem[2].derivative(17)==-2
    print('All label pivots in the non-intermediate charts verified.')


def intermediate():
    # Same five columns as the octic chart, with ord(R)=0 now imposed.
    strict=[(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)]
    weak=[(0,1,0,-1,-1),(0,1,1,-1,0),(0,0,1,0,-1),
          (1,0,0,0,0),(-1,0,0,0,0)]
    rays=middle.rays5(strict+weak)
    assert len(rays)==6 and middle.Matrix(rays).rank()==4
    @lru_cache(None)
    def lead(vv):
        vals=[middle.dotw(vv,ray) for ray in rays]
        assert min(vals)>=0,(vv,vals)
        zero=[ray for ray,mm in zip(rays,vals) if not mm]
        return not any(all(middle.dotw(ray,h)==0 for ray in zero) for h in strict)
    left=middle.known(Z,Q1)
    right=middle.known(Z,Q2)
    args=list(ctx.gens())
    args[:4]=[b,a,g,f]
    args[8:10]=[r,s]
    flip=[0,2,1,3,4,6,5,7,9,8,10]
    for idx,pp in enumerate(E):
        terms={}
        for mm,cc in pp.to_dict().items():
            ll,mu,A0,B1=weight4(idx,mm)
            if lead((0,ll,mu,A0,B1)):
                terms[mm]=cc
        got=middle.scale(ctx.from_dict(terms),idx)
        want=left[idx]+right[flip[idx]].compose(*args)-middle.base0()[idx]
        if idx==3:
            want+=(eta-H*x)*u*sg/2
        assert got==want,idx
    middle.project(False)
    print('Finite high slots: all six rays, full eleven heads, same Q projection.')


def weight4(idx,mm):
    ia=int(idx not in (2,6,9))
    ib=int(idx not in (1,5,8))
    hh=int(idx>=4)*2+int(idx>=8)
    kM=[2,3,3,3,0,1,1,1,0,0,0][idx]
    # y4 denotes d, whose exponent in lambda is zero, just as for the original label
    _,ll,aa,bb=weight(mm[:20]+(0,)+mm[21:],True)
    pa=hh-mm[5]-2*mm[7]
    qa=hh-mm[5]-mm[7]-mm[8]-mm[9]
    if idx>=4:assert min(pa,qa)>=0
    mu=kM+pa+qa-mm[2]-mm[3]-mm[4]-2*mm[6]-mm[8]-mm[9]-mm[20]
    return tuple(map(int,(ll,mu,aa+mm[20]-ia,bb+mm[20]-ib)))


def lift(swapped):
    # After orientation Q1 is the active column. Degrees in M,K; for
    # unswapped K=L, else L=MK and K=A. Reorient the result back at the end.
    seq=[0,2,1,3,4,6,5,7,9,8,10] if swapped else list(range(11))
    h=labels[3]
    def get(idx):
        ii=seq[idx]
        lim=2 if ii==1 else 1
        terms={}
        for mm,cc in E[idx].to_dict().items():
            ll,mu,aa,bb=weight4(idx,mm)
            if swapped:
                mu+=ll+bb
                kk=ll+aa
            else:
                mu+=aa-bb
                kk=ll+aa
            assert min(mu,kk)>=0
            deg=mu+(kk if swapped else 0)+sum(int(mm[jj]) for jj in
                           (0,1,4,6,20,3 if swapped else 2,9 if swapped else 8))
            assert deg>=lim,(idx,mm,deg)
            if deg==lim and (swapped or not kk):
                terms.setdefault((mu,kk),{})[mm]=cc
        got=Z
        for (mu,kk),dic in terms.items():
            assert kk in (0,2)
            vv=middle.scale(ctx.from_dict(dic),idx)
            if swapped:
                args=list(ctx.gens())
                args[:4]=[b,a,g,f]
                args[8:10]=[r,s]
                vv=vv.compose(*args)
            assert vv.degrees()[23]<=0
            got+=h**mu*vv.subs({22:1})
        return got
    Q,P,vec,low=(Q2,-w/8,B0,37) if swapped else (Q1,Z,A0,38)
    G=vec.subs({0:0,1:0,2:0,3:0})
    W=G.derivative(4).subs({4:0})
    V=G.subs({4:0})
    assert G==-Q*x**2/3+W*x+V
    assert W.derivative(24)==-Q and V.derivative(24).derivative(24)==-2*Q
    assert V.derivative(low)==1
    assert not W.derivative(low)
    poly=2*W**2+3*Q*V
    assert poly.derivative(24).derivative(24)==-2*Q**2
    assert poly.derivative(low)==3*Q
    mixed=V1.subs({0:0,1:0,2:0,3:0})
    expected={
        0:2*f*g/3,
        1:f*u-x*s-x**2*Q/3+h*x*W+h**2*V+P*g**2/3,
        2:g*u-x*r,
        3:-x*g*Q/3+2*h*g*W/3,
        4:-2*pi*f*g/3-eta/3+2*pi**2*s*r,
        5:-f+2*s,
        7:-6*a*g-4*a*r+b*Q-2*f*g/3-2*pi*f*r-2*pi*g*s+eta/2+
            h*(-mixed-2*pi*g*W/3),
        8:-8*a-2*f-3*pi*s-pi*h*W
    }
    for ii,want in expected.items():
        got=get(seq[ii])
        assert got==want,(ii,got-want)
    print('Critical chart, swap =',swapped,'full residuals and quadratic label pivot verified.')


if __name__=='__main__':
    heads()
    dimension()
    intermediate()
    lift(False)
    lift(True)
