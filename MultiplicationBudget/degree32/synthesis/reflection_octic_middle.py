"""Intermediate constant scale: exact cones and two one-variable projections."""
from reflection_octic_quartic import (
    a,b,f,g,x,t,u,c,s,r,y,w,n,m,p,q,j,i,k,l,labels,Et,ee,Z,O,ctx,H,eta,coeff
)
from reflection_octic_pencil import Matrix
from flint import fmpq
from reflection_octic_scales import weight
from itertools import combinations
from functools import lru_cache
from math import gcd

def dotw(vv,ww):
    return sum(ii*jj for ii,jj in zip(vv,ww,strict=True))
@lru_cache(None)
def deti(mat):
    if len(mat)==1:return mat[0][0]
    return sum((-1)**ii*cc*deti(tuple(ww[:ii]+ww[ii+1:] for ww in mat[1:])) for ii,cc in enumerate(mat[0]) if cc)

def rays5(sys):
    out=set()
    for rows in combinations(sys,4):
        vv=tuple((-1)**idx*deti(tuple(rr[:idx]+rr[idx+1:] for rr in rows)) for idx in range(5))
        g0=gcd(*vv)
        if g0:
            for sign in [1,-1]:
                vec=tuple(ii*sign//g0 for ii in vv)
                if all(dotw(vec,rr)>=0 for rr in sys):out.add(vec)
    return sorted(out)
# R, L, M, A', B' ; M=max(|p|,|q|), p=t/c, q=c/t^2

def cone(sec):
    strict=[(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)]
    if not sec:strict.append((0,0,0,0,1))
    weak=[(5,1,0,-1,-1),(6,int(sec),1,-1,0),(7,int(not sec),1,0,-1),(3,int(not sec),1,2,-1)]
    if not sec:weak+=[(0,0,1,-1,2)]
    rays=rays5(strict+weak)
    assert len(rays)==11 and Matrix(rays).rank()==Matrix(strict+weak).rank()==5
    @lru_cache(None)
    def lead(vv):
        vals=[dotw(vv,ray) for ray in rays]
        if min(vals)<0:return -1
        zero=[ray for ray,mm in zip(rays,vals) if not mm]
        if not any(all(dotw(ray,h)==0 for ray in zero) for h in strict):return 1
        return 0
    return lead

def scan(sec):
    lead=cone(sec)
    out=[]
    for idx,pp in enumerate(Et[:4]+ee):
        ia=int(idx not in (2,6,9))
        ib=int(idx not in (1,5,8))
        # E4,5,6,7 *h^2, E8,9,10 *h^3. E1..3 *M^3, E0*M^2.
        hh=int(idx>=4)*2+int(idx>=8)
        kM=[2,3,3,3,0,1,1,1,0,0,0][idx]
        n0={}
        bad={}
        for mm,cc in pp.to_dict().items():
            wt=weight(mm[:20]+(0,)+mm[21:],False)
            if sec:
                if mm[1]+mm[3]+mm[9]+mm[20]+sum(mm[ii] for ii in [11,12,14,16,19,*range(21,41,2)])>1:continue
                wt=weight(mm[:20]+(0,)+mm[21:],True)
            rr,ll,aa,bb=wt
            pa=hh-mm[5]-2*mm[7]
            qa=hh-mm[5]-mm[7]-mm[8]-mm[9]
            mu=kM+pa+qa-mm[2]-mm[3]-mm[4]-2*mm[6]-mm[8]-mm[9]-mm[20]
            v=tuple(map(int,(rr,ll,mu,aa+mm[20]-ia,bb+mm[20]-ib)))
            if idx>=4:assert min(pa,qa)>=0,(idx,mm,pa,qa)
            val=lead(v)
            if val==1:n0[mm]=cc
            if val==-1:bad[mm]=cc
        assert not bad,(idx,len(bad))
        out.append(ctx.from_dict(n0))
    return out

# After orienting the principal direction as B, m is the coefficient of the
# quadratic column, j of the label column. p,q represent pi/M,sigma/M.

def lowhead(first):
    P=m if first else Z
    Q=Z if first else j
    T=20*b**3*P+b*Q
    rows=[
        -eta*q/3-2*p*q*f*g/3+2*p*p*s*r-p**2*q**2*g**3*P/27,
        -f+2*s+P*(-p*q*g*g/3+p*p*r*r),
        -g+2*r,
        eta/2-6*(a*g+b*f)-4*(a*r+b*s)-2*p*(f*r+g*s)-2*q*f*g/3+T+P*(-2*b*g*g*p*q-2*b*p*p*r*r-p*p*q*g*g*r/3),
        -8*a-3*p*s-2*q*f+P*(-6*b*g*p*q-4*b*r*p*q-g*g*p*q*q/3-2*g*r*p*p*q),
        -8*b-3*p*r-2*q*g,
        -8*a*b+n/3-9*p*(a*r+b*s)-4*p*p*s*r+q*(2*eta/3-6*(a*g+b*f)+2*T)
        -4*p*q*(f*r+g*s)/3+2*p*q*Q*r/3+
        P*(-9*b*b*g*p*q+10*b*b*p*q*r-b*p*q*q*g*g-6*b*p*p*q*g*r-2*p**3*q*g*r*r/3)]
    return rows

def hihead(first):
    P=m if first else Z
    Q=Z if first else j
    T=20*b**3*P+b*Q
    return [
      -H*x**2/6-T*x+2*f*g/3,
      -8*a*x**3+5*f*x**2/3+f*u+P*(-20*b**2*x**2+g*g/3)-Q*x*x/3,
      -8*b*x**3+5*g*x**2/3+g*u,
      (40*a*b-n/3)*x**3-25*(a*g+b*f)*x**2/3+4*f*g*x/3+
      u*(-eta/2+3*(a*g+b*f)-T)+
      P*(100*b**3*x**2-20*b**2*g*x+b*g*g)+Q*(5*b*x**2-g*x)/3]

def reduce0(first):
    rows=hihead(first)+lowhead(first)
    rows=[vv.subs({3:1}) for vv in rows]
    for idx,vi in [(6,9),(9,1),(5,8),(8,0),(7,20),(10,12)]:
        vv=rows[idx]
        coef=vv.derivative(vi)
        assert coef.total_degree()==0 and coef
        val=ctx.gens()[vi]-vv/coef
        args=list(ctx.gens())
        args[vi]=val
        rows=[pp.compose(*args) for pp in rows]
        if idx==6:vals=list(ctx.gens());vals[3]=O
        vals=[pp.compose(*args) for pp in vals]
    return rows,vals

# Use spare labels for Pi,Sigma and force variables to avoid losing label names
pi,sg=labels[1:3]

def scale(vv,idx):
    hh=int(idx>=4)*2+int(idx>=8)
    d0={}
    for mm,cc in vv.to_dict().items():
        aa,bb=hh-2*mm[7]-mm[5],hh-mm[7]-mm[5]-mm[8]-mm[9]
        if idx in (1,2,3):bb+=1
        assert min(aa,bb)>=0
        assert mm[21]==mm[22]==0
        key=mm[:5]+(0,mm[6],0)+mm[8:21]+(aa,bb)+mm[23:]
        assert key not in d0
        d0[key]=cc
    return ctx.from_dict(d0)

def known(oddP,oddQ):
    def divert(vv,first):
        args=list(ctx.gens())
        args[13]=oddP
        args[16]=oddQ
        args[14],args[15]=pi,sg
        return vv.compose(*args)
    def full(first):
        hi=hihead(first)
        padded=[hi[0],hi[1]*sg-x*s,hi[2]*sg-x*r,hi[3]*sg+5*x*(a*r+b*s)]
        return [divert(vv,first) for vv in padded+lowhead(first)]
    left=full(True);right=full(False)
    return [aa+bb-cc for aa,bb,cc in zip(left,right,base0())]

def base0():
    hi=hihead(True)
    padded=[hi[0],hi[1]*sg-x*s,hi[2]*sg-x*r,hi[3]*sg+5*x*(a*r+b*s)]
    args=list(ctx.gens());args[13]=Z;args[14],args[15]=pi,sg
    return [vv.compose(*args) for vv in padded+lowhead(True)]

def test(sec):
    h=[scale(vv,idx) for idx,vv in enumerate(scan(sec))]
    left=known(Z if sec else O,q-7*y*m/8+(Z if sec else 35*y**3/128))
    rt=known(-w/8,p-7*w*m/8 if sec else Z)
    args=list(ctx.gens());args[0:4]=[b,a,g,f];args[8:10]=[r,s]
    right=[rt[idx].compose(*args) for idx in [0,2,1,3,4,6,5,7,9,8,10]]
    for ii,(vv,pp,qq,zz) in enumerate(zip(h,left,right,base0())):
        extra=Z
        if ii==3:extra=(eta-H*x)*u*sg/2
        if ii==10 and not sec:extra=(g-2*r)*pi*sg*y**3/512
        assert vv==pp+qq-zz+extra
    print('Pencil',int(sec)+1,'11 rays, all eleven heads verified.')


def project(first):
    ll,vs=reduce0(first)
    assert all(not ll[ii] for ii in [5,6,7,8,9,10])
    assert ll[4].derivative(2)==p**2/2+20*q**2/9
    force=13 if first else 16
    # If f and the two column coefficients vanish, the other A entries vanish.
    assert all(not vv.subs({2:0,force:0}) for vv in [vs[0],vs[8],vs[20],vs[12]])
    assert ll[4]==f*ll[4].derivative(2)+ctx.gens()[force]*ll[4].derivative(force)
    sub={13:int(first),16:int(not first),15:1}
    ff=ll[4].derivative(2).subs(sub)
    num=-ll[4].subs(sub).subs({2:0})
    def rep(vv):
        vv=vv.subs(sub)
        assert vv.degrees()[2]<=1
        return vv.subs({2:0})*ff+vv.derivative(2)*num
    hs=rep(H.compose(*vs))
    es=rep(vs[20])
    ts=rep((20*b**3*m if first else b*j).compose(*vs))
    d1=rep(ll[1]-f*ll[2]-x*(vs[8]-f*vs[9]))
    assert d1.degrees()[6]<=0
    F0=-es**2-6*ts*es+4*num*hs
    deg=int(d1.degrees()[4])
    B1=sum((coeff(d1,ii)*es**ii*hs**(deg-ii) for ii in range(deg+1)),Z)
    assert hs.gcd(es+6*ts)==1
    assert all(not val or ii==14 for vv in [F0,B1,hs,es,ts] for ii,val in enumerate(vv.degrees()))
    assert F0.gcd(B1)==(O if first else p+4*O/3)
    print('P' if first else 'Q','degree',F0.total_degree(),B1.total_degree(),'gcd',F0.gcd(B1))
    if not first:
        sub[14]=fmpq(-4,3)
        sub[2]=0
        assert num.subs({14:sub[14]})==0
        assert [vs[ii].subs(sub) for ii in [0,1,2,3,8,9,20,12]]==[Z,Z,Z,O,Z,O/2,Z,4*O/3]
    sub={13:int(first),16:int(not first),14:1,15:0}
    sub[2]=fmpq(1,4) if first else fmpq(0)
    assert not ll[4].subs(sub)
    assert not H.compose(*vs).subs(sub)
    value=vs[20].subs(sub)
    assert value and value!=-6*(20*vs[1]**3*m+vs[1]*j).subs(sub)
    print('Other chart: H=0, eta=',value,'incompatible.')




def lift(chart):
    # logs of A',B' in R M K; K=L for 2, L=R^4 M K for 1,3
    LL=(4,1,1) if chart!=2 else (0,0,1)
    AA={1:(6,1,0),2:(6,1,1),3:(2,0,1)}[chart]
    BB={1:(3,0,1),2:(-1,-1,0),3:(7,1,0)}[chart]
    swapped=chart==3
    seq=[0,2,1,3,4,6,5,7,9,8,10] if swapped else list(range(11))
    # order Delta of a,b,f,s,X,U,eta. delta>=M,K
    for idx in seq:
        ii=seq[idx]
        pp=(Et[:4]+ee)[idx]
        ia=int(idx not in (2,6,9))
        ib=int(idx not in (1,5,8))
        hh=int(idx>=4)*2+int(idx>=8)
        kM=[2,3,3,3,0,1,1,1,0,0,0][idx]
        terms={}
        if ii in (6,9,10):continue
        bad=[]
        lim=2 if ii==1 else 1
        for mm,cc in pp.to_dict().items():
            fake=mm[:20]+(0,)+mm[21:]
            if chart!=1 and mm[1]+mm[3]+mm[9]+mm[20]+sum(mm[jj] for jj in [11,12,14,16,19,*range(21,41,2)])>1:continue
            rr,ll,aa,bb=weight(fake,chart!=1)
            pa=hh-mm[5]-2*mm[7]
            qa=hh-mm[5]-mm[7]-mm[8]-mm[9]
            mu=kM+pa+qa-mm[2]-mm[3]-mm[4]-2*mm[6]-mm[8]-mm[9]-mm[20]
            A0=aa+mm[20]-ia
            B0=bb+mm[20]-ib
            rr,mu,kk=[int(d0+ll*l0+A0*w1+B0*w2) for d0,l0,w1,w2 in zip((rr,mu,0),LL,AA,BB)]
            if min(rr,mu,kk)<0:bad.append((rr,mu,kk))
            deg=mu+(kk if chart!=2 else 0)+sum(int(mm[jj]) for jj in (0,1,4,6,20,3 if swapped else 2,9 if swapped else 8))
            assert deg>=lim,(ii,deg,lim)
            if deg==lim and not rr and not(chart==2 and kk):
                terms.setdefault((mu,kk),{})[mm]=cc
        assert not bad
        got=Z
        mu0=labels[3]  # formal small mu, not an original label
        for (mu,kk),dic in terms.items():
            assert kk in (0,2)
            vv=scale(ctx.from_dict(dic),idx)
            if swapped:
                args=list(ctx.gens())
                args[:4]=[b,a,g,f]
                args[8:10]=[r,s]
                vv=vv.compose(*args)
            assert vv.degrees()[23]<=0
            got+=mu0**mu*vv.subs({22:1})
        smallQ={1:q-7*y*m/8+35*y**3/128,2:q-7*y*m/8,3:p-7*w*m/8}[chart]
        smallP={1:O,2:Z,3:-w/8}[chart]
        expected={
            0:2*f*g/3,
            1:f*u-x*s-(x**2/3+mu0*x+mu0**2)*smallQ+smallP*g**2/3,
            2:g*u-x*r,
            3:-(x+2*mu0)*g*smallQ/3,
            4:-2*pi*f*g/3-eta/3+2*pi**2*s*r,
            5:-f+2*s,
            7:-6*a*g-4*a*r+b*smallQ-2*f*g/3-2*pi*f*r-2*pi*g*s+eta/2+
                mu0*(n+2*pi*g*smallQ/3),
            8:-8*a-2*f-3*pi*s+pi*mu0*smallQ
        }
        assert got==expected[ii],(ii,got-expected[ii])
    print('Local chart',chart,'all gaps and first/second coefficients verified.')


if __name__=='__main__':
    for flag in (False,True):
        test(flag)
        project(flag)
    for chart in [1,2,3]:
        lift(chart)
