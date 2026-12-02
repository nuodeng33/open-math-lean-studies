"""Finite half-difference angular projection at the vanishing sextic-head prefix."""
from flint import fmpq_mpoly_ctx
from sextic_resonance import one,zero,q,series,multiply,add,scale,quotient,remainder,F


def main():
    d=-9*one/160
    C=[one,zero,one,one/4,zero,one/8,zero,d,zero]
    Y=[one,zero,zero,one]+[zero]*29
    W=series(series(Y,C,17),[],17,sqrt=True)
    H=series(multiply(C,C,17),W,17)
    T=series(W,C,17);J=series(C,W,17)
    sigma=(-T[9]+T[6]*J[3]+T[7]*J[2])/2
    phi=W[17]+q*q*H[9]/2+(-W[14]-q*q*H[6]/2)*J[3]+(-W[15]-q*q*H[7]/2)*J[2]
    t=-phi/sigma
    assert t==(1600*q*q+261)/1472 and sigma==-23*one/160
    y=(-W[14]-q*q*H[6]/2+t*T[6]/2)/q
    z=(-W[15]-q*q*H[7]/2+t*T[7]/2)/q
    D=add(W[:13][::-1],scale(q,C[::-1]),scale(q*q/2,H[:5][::-1]))
    V=quotient(Y[::-1],multiply(D,D,24));M=quotient(D,V)
    def low(u,c):
        den=add(D,scale(u,M),[c,z,y])
        n=remainder(Y[::-1],den)
        n=add(n,scale(-n[8],V))
        return [n[j] for j in (11,9,7,6,5,3)]
    ctx=fmpq_mpoly_ctx.get(("w","u"))
    w,u=ctx.gens()
    def lift(p):
        return sum((w**i[0]*int(c.numerator)/int(c.denominator)
                    for i,c in p.items()),ctx.constant(0))
    coeff=[]
    for cc in (0,1,2):
        samples=[low(i*one,cc*one) for i in (0,1,-1,2,3)]
        rows=[]
        for a,b,c,d,check in zip(*samples):
            quad=(b+c)/2-a; cub=(d-4*quad-b+c-a)/6
            a1=b-a-quad-cub
            assert a+3*a1+9*quad+27*cub==check
            pp=[a,a1,quad,cub];den=q.numer**4
            assert all(not den.rem(x.denom) for x in pp)
            rows.append(sum((lift(x.numer*den.exquo(x.denom))*u**i for i,x in enumerate(pp)),ctx.constant(0)))
        coeff.append(rows)
    a,b,c=coeff
    slope=[h-j for h,j in zip(b,a)]
    assert all(l==n+2*k for l,n,k in zip(c,a,slope))
    guards=[14080*w*w-109,471040*w**3+101120*w*w-2811]
    assert guards[0].gcd(guards[1]).degrees()==(0,0)
    for i,guard in zip((1,2), guards):
        expected=w**3*guard
        assert not expected%slope[i] and not slope[i]%expected
        ps=[slope[i]*n-a[i]*k for j,(n,k) in enumerate(zip(a,slope)) if j!=i]
        for j,p in enumerate(ps):
            while p and not p%w: p=p//w
            ps[j]=p
        assert [p.degrees()[1] for p in ps[1:]]==[2,3,3,3]
        g=ps[1].resultant(ps[2],1)
        # The eleventh slot loses degree upon specialization; avoid it entirely.
        for p in ps[3:]:
            g=g.gcd(ps[1].resultant(p,1))
        expected=w**4*guard**2
        assert not g%expected and not expected%g
    assert (y*q).numer.get((0,),0)*one/(y*q).denom.LC==183*one/11776
    assert (z*q).numer.get((0,),0)*one/(z*q).denom.LC==981*one/471040
    print("Two coprime constant-shift pivots exclude every nonzero finite half-difference.")


if __name__=="__main__":
    main()
