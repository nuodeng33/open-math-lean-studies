"""No new real or complex poles on the linear residual line."""
from a_linear_endpoint import endpoint
from a_linear_head import (G1,ctx,sp,zero,one,l,w,S,R,norm,inverse,indices)
from functools import lru_cache

limit=10


def terms(vv):
    out={}
    for mm,c in vv.to_dict().items():
        deg=sum((23-j)*mm[j] for j in range(7,22))+sum((35-j)*mm[j] for j in range(22,35))
        if deg>limit:
            continue
        key=tuple([deg]+[mm[j] for j in indices])
        yy=(0,0,0,mm[3],0,0,0)+mm[7:34]+(sum(mm[22:]),)
        out.setdefault(key,{})[yy]=out.setdefault(key,{}).get(yy,0)+c
    return [(key,ctx.from_dict(dd)) for key,dd in out.items()]


def series():
    eq=[terms(v0) for v0 in G1]
    M=inverse()
    slots=[[head]+[zero]*limit for head in (-one,-2*l,zero,zero,zero)]

    @lru_cache(None)
    def power(ex,d):
        if not any(ex):
            return zero if d else one
        j=next(j for j,h in enumerate(ex) if h)
        prev=tuple(h-int(i==j) for i,h in enumerate(ex))
        return sum((slots[j][k]*power(prev,d-k) for k in range(d+1)),zero)

    def term(ii,d):
        return norm(sum((pp*power(key[1:],d-key[0]) for key,pp in eq[ii] if key[0]<=d),zero))
    assert not any(term(i,0) for i in range(8))
    for d0 in range(1,limit+1):
        bb=[term(i,d0) for i in range(5)]
        for j in range(5):
            slots[j][d0]=-norm(sum((aa*cc for aa,cc in zip(bb,M[j])),zero))
        power.cache_clear()
        assert not any(term(i,d0) for i in range(5))
        if d0<9:
            assert not slots[4][d0] and not any(term(ii,d0) for ii in (5,6,7))
    C=slots[4][9]
    assert [term(ii,9) for ii in (5,6,7)]==[norm(a0*C) for a0 in (-18*l**2,-4*l,-26*l**2)]
    assert len(C.to_dict())==115
    assert ctx.from_dict({mm:c for mm,c in C.to_dict().items() if mm[34]==9})==-715*w**16*R[15]**9/32768
    A0=(-S[7]+(S[9]*S[14]+S[10]*S[13]+S[11]*S[12])/2
        -3*S[11]*S[14]**2/8-3*S[12]*S[13]*S[14]/4-S[13]**3/8+5*S[13]*S[14]**3/16)
    assert C.subs({34:0})==-l**2*A0
    assert C.derivative(14)==l**2
    print("Jacobian 64*L^8. All degrees through nine checked in all eight rows.")



    def diag(pp,k):
        out={}
        for m,c in pp.to_dict().items():
            i=m[3]-m[2]+2*m[34]-k
            key=(0,0,0,i,*m[4:])
            assert i>=0 and key not in out
            out[key]=c
        return ctx.from_dict(out)
    a=diag(C,2)
    b=diag(norm(term(5,10)+18*l*l*slots[4][10]),3)
    hh=[one]
    for i in range(1,11):
        t=(S[16-i] if i>1 else zero)-R[15]*(one if i==1 else R[16-i])
        hh.append((t-sum((hh[j]*hh[i-j] for j in range(1,i)),zero))/2)
    assert a==2*hh[9] and b==8*hh[10]+(3*one/2-12*l**3)*R[15]*a
    print("Ninth and tenth weights agree with consecutive square-root coefficients.")


def exceptional():
    A,r=sp.symbols("A r")
    p,q,_,b,_=endpoint(with_k=True)
    for j in (0,1):
        def cut(f):
            return sum(sp.Rational(str(c))*A**m[6]*r**m[34]
                       for m,c in f.subs({3:j,**{k:0 for k in range(7,34)}}).to_dict().items())
        gb=sp.groebner([cut(p),cut(b),cut(q)*r],A,r,domain=sp.QQ)
        if j==0:
            assert not gb.reduce(A*r**5)[1] and not gb.reduce(A**5+15*A**2*r**2/112)[1]
        else:
            assert not gb.reduce(r**9)[1] and not gb.reduce(A**9)[1]
            assert sp.diff(cut(p),A).subs({A:0,r:0})==8
    def first(f):
        def wt(m):
            return (m[3]+m[6]+sum((23-j)*m[j] for j in range(7,22))
                    +sum((34-j)*m[j] for j in range(22,34)))
        return ctx.from_dict({m:c for m,c in f.to_dict().items() if wt(m)<=1}).subs({34:1})
    assert [first(f) for f in (p,b,q)]==[(3*R[14]-5*l)/4,5*(l-R[14])/8,-5*ctx.gen(6)/4]
    u=ctx.gen(1)
    pol=[pp.subs({0:0,2:0,3:0,4:0,6:0,**{i:0 for i in range(7,34)}}) for pp in G1[:6]]
    assert pol==[0,0,3*u**2-u*R[15]+4*u+1,0,0,0]
    print("Both charts at the endpoint, exact section and three pivots checked.")


if __name__=="__main__":
    series()
    exceptional()
