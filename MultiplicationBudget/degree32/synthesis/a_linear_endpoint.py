"""The singular endpoint of the finite-amplitude line, exact weighted terms."""
from a_linear_head import G1, ctx, zero, one, u, w, l, g, S, R, sp, lru_cache

degree=13


def terms(vv):
    args=list(ctx.gens())
    args[1]=u-one
    args[2]=w-2*l
    out={}
    for mm,c in vv.compose(*args).to_dict().items():
        deg=mm[3]+2*mm[6]
        deg+=sum(mm[j]*(23-j) for j in range(7,22))+sum(mm[j]*(37-j) for j in range(22,35))
        if deg>degree:
            continue
        key=tuple([deg]+[mm[j] for j in (1,2,4,0)])
        yy=(0,0,0,mm[3],0,0,mm[6])+mm[7:34]+(sum(mm[22:]),)
        out.setdefault(key,{})[yy]=out.setdefault(key,{}).get(yy,0)+c
    return [(key,ctx.from_dict(dic)) for key,dic in out.items()]


def endpoint(with_k=False):
    eq=[terms(vv) for vv in G1]
    slot=[[zero]*(degree+1) for _ in range(4)]

    @lru_cache(None)
    def power(ex,d):
        if not any(ex):
            return zero if d else one
        j=next(j for j,h in enumerate(ex) if h)
        prev=tuple(h-int(i==j) for i,h in enumerate(ex))
        return sum((slot[j][k]*power(prev,d-k) for k in range(d+1)),zero)

    def term(ii,d):
        return sum((pp*power(key[1:],d-key[0]) for key,pp in eq[ii] if key[0]<=d),zero)

    args=[zero,-one]+[zero]*33
    jac=sp.Matrix([[sp.Rational(str(G1[ii].derivative(jj).compose(*args)))
                     for jj in (1,2,4,0)] for ii in range(4)])
    assert jac==sp.Matrix([[0,-2,0,0],[0,0,-2,-sp.Rational(1,2)],
                           [-2,0,0,0],[0,0,4,2]])
    inv=jac.inv()
    out={}
    assert not any(term(i,0) for i in range(8))
    for d in range(1,degree+1):
        rhs=[term(ii,d) for ii in range(4)]
        for jj in range(4):
            slot[jj][d]=-sum(int(inv[jj,kk].p)*rhs[kk]/int(inv[jj,kk].q) for kk in range(4))
        power.cache_clear()
        assert not any(term(i,d) for i in range(4))
        for ii,vv in enumerate([slot[3][d]]+[term(j,d) for j in range(4,8)]):
            if vv:
                out[d,ii]=vv
    assert set(out)=={(10,1),(10,2),(10,4),(11,0),(12,3),(13,1),(13,2),(13,4)}
    P=out[10,1]
    assert out[10,2]==out[10,4]==-2*P
    Q=out[11,0]
    D=out[12,3]
    U=out[13,2]+2*out[13,1]
    V=out[13,4]+2*out[13,1]
    for jj,pp in enumerate([P,Q,D,U]):
        assert pp.derivative(13-jj)==[-2,1,2,2][jj]
        for idx in range(7,13-jj):
            assert pp.degrees()[idx]<=0
    for pp in (P,Q,D,U,V):
        assert not any(pp.degrees()[j]>0 for j in (1,2,4,5,0))
    print("Jacobian at the endpoint, orders 10,11,12,13 and S6,S5,S4,S3 pivots checked.")
    return [P,Q,D,U,V] if with_k else [P,D,U,V]


def check():
    A,r=sp.symbols('A r')
    rows=endpoint()
    sub={j:0 for j in range(7,34)}
    for value in (0,1):
        def convert(pp):
            return sum(sp.Rational(str(c))*A**mm[6]*r**mm[34]
                       for mm,c in pp.subs({3:value,**sub}).to_dict().items())
        polynomials=[convert(pp) for pp in rows]
        gb=sp.groebner(polynomials,A,r,domain=sp.QQ)
        if value==0:
            assert not gb.reduce(A**8)[1] and not gb.reduce(r**5)[1]
        else:
            assert not gb.reduce(r**9)[1]
            assert not gb.reduce(512*A+969*r**8-408*r**7+182*r**6-88*r**5+
                                 48*r**4-32*r**3+32*r**2-128*r)[1]
            assert polynomials[0].diff(A).subs({A:0,r:0})==8
        print('Exact bivariate endpoint basis verified, l =',value)


if __name__=="__main__":
    check()
