"""Finish the joint physical axis using the first six rows only."""
from a_shift_high import ctx,ee,K,g,u,w,l,a,b,p,q,T,L,zero,one,S,R,residue
from a_shift_zero import symbols,names,sp
from a_joint_certificate import amplitude
from a_joint_jet import normal
from functools import lru_cache


def unbounded_g():
    args=list(ctx.gens())
    args[1:7]=[zero,zero,K*l,zero,b,one]
    args[7:]=[zero]*28
    args[34]=K*u*b
    def f(e,i):
        v=e.compose(*args)
        assert not v%K**i
        return symbols(v//K**i)
    rows=[f(ee[0],2),f(L,1),f(q*ee[1]-p*ee[2],3),f(ee[3],3)]
    k,r,x,z=names[0],names[1],names[3],names[5]
    rows=[sp.expand(sp.cancel(row/z)).subs({z**2:z}) for row in rows]
    for label,var in ((k,r),(r,k)):
        sys=[row.subs({label:0}) for row in rows]
        assert list(sp.groebner(sys,var,x,z,domain=sp.QQ))==[1]
    print("No unbounded G on either joint K chart.")


def small():
    args=list(ctx.gens())
    args[:7]=[K,K*u,K*w,K*l,K*K*g,b,one]
    args[34]=one
    fs=[]
    ws=[1,2,2,2,3,3,2]
    for pp,d,n in zip(ee,[2,3,3,3,5,5,5],ws):
        for m in pp.monoms():
            assert amplitude(m)>=d and m[0]+sum(m[1:5])+m[4]>=n
        f=ctx.from_dict({m:c for m,c in pp.to_dict().items() if amplitude(m)==d})
        assert not f.compose(*args)%K**n
        fs.append(f.compose(*args)//K**n)
    RR=list(R)
    RR[15]=one
    m=[residue([zero]*i+RR,S) for i in range(8)]
    def moment(i):
        return l*m[i]+b*m[i+1]+m[i+2]+m[i+4]
    pp=[f.subs({0:0}) for f in fs]
    assert pp[0]==moment(0) and pp[1]==moment(1)
    assert pp[2]+(1-S[14])*pp[0]==moment(2)-u
    assert 2*pp[4]+(b-S[13])*pp[0]+(1-S[14])*pp[1]==moment(3)-m[1]*u
    assert pp[5]==u*m[1]-w/2
    assert pp[6]==one/4
    assert not fs[5].derivative(0).subs({0:0,1:0,2:0})
    assert fs[6].derivative(22)==2*K**2*u
    point=[zero]*35
    point[5]=b
    point[4]=1-3*b*b
    assert not any(f.compose(*point) for f in fs[:6])
    assert pp[3].derivative(4)==-one
    assert fs[1].derivative(0).compose(*point)==5*b**4-15*b*b+1
    assert (fs[2]+fs[0]).derivative(0).compose(*point)==b*(b**4-20*b*b+7)
    assert (2*fs[4]+b*fs[0]+fs[1]).derivative(0).compose(*point)==-15*b**4+21*b*b-1
    print("Small-epsilon moment rows and both simple eighteen-fold limits.")


D=12
degree=(2,3,3,3,5,5)


def hom(ii):
    out={}
    for mm,cc in ee[ii].to_dict().items():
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
    eq=[hom(jj) for jj in range(6)]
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

    assert not any(coeff(j,0) for j in range(6))
    for d0 in range(1,D+1):
        a0,a1,a2,a4=[coeff(jj,d0) for jj in [0,1,2,4]]
        g1=normal(-a4*u/4)
        u1=(a1-4*g1)/2
        w1=(a2-4*b*g1)/2
        ar[0][d0],ar[1][d0],ar[2][d0],ar[3][d0]=map(normal,[u1,w1,g1,-a0+4*b*u1+4*w1])
        mul0.cache_clear()

        assert not any(coeff(j,d0) for j in (0,1,2,4))
        if d0<10:assert not coeff(3,d0)
        if d0<12:assert not coeff(5,d0)
    A=coeff(3,10)
    B=coeff(5,12)
    assert all(m[0]==m[5]-m[1]+1 for f in (A,B) for m in f.monoms())
    assert A.derivative(14)==-K and not A.derivative(13)
    assert A.subs({j:0 for j in range(7,34)})==5720*b**9*K**10
    assert B.derivative(13)==-4*K*K*b
    print("No dominant ell: the first two residue conditions have incompatible S6 pivots.")


def orient():
    t,e,Y,tau,U,V,L,G=sp.symbols("t e Y tau U V L G")
    k=t**11*Y**5*tau*e
    vv=sp.Matrix([k,k*U/(t**6*Y**3),k*V/(t**7*Y**3),
                  k*L/(t**4*Y**2),k**2*G/(t**8*Y**4)])
    uu=sp.Matrix([1/(t**3*Y),1/(t**2*Y)])
    J=vv.jacobian([e,U,V,L,G]).det()*uu.jacobian([Y,t]).det()
    assert sp.cancel(J+Y**15*e**5*t**35*tau**6)==0
    assert sum([1,2,2,2,3,3,2])==15
    assert 344-17*26-2*15-4==-132
    assert 344-17*26-15-3==-116
    assert 18766+2*2*18==18838


if __name__=="__main__":
    unbounded_g()
    small()
    mainjet()
    orient()
