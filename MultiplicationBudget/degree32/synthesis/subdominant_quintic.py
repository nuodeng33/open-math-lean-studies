"""Ramification obstructions in the sextic-dominant, divergent quintic chart."""
from flint import fmpq_mpoly_ctx
from dominant_octic_head import (
    F, q, one, zero, series, multiply, remainder, add, scale,
)


def high(linear, constant):
    # input scaled by sqrt(A); the first odd slot is divided by B/A^(3/2).
    c = [one, zero, one, one, zero, 5*one/2, zero, linear, constant]
    Y = [one]+[zero]*32
    W = series(series(Y, c, 17), [], 17, sqrt=True)
    H = series(multiply(c, c, 17), W, 17)
    J = series(c, W, 17)
    a2 = -W[14]-q*q*H[6]/2
    a1 = -W[15]-q*q*H[7]/2
    phi = W[17]+q*q*H[9]/2+a2*J[3]+a1*J[2]
    return c, W, H, a2, a1, phi


def main():
    gap = high(zero, zero)[1][13]
    slope = high(one, zero)[1][13]-gap
    assert gap == -441*one/256 and slope == 35*one/32
    # h = 10 independently of the remaining normalized linear coefficient.
    linear = (-5*q*q-gap)/slope
    assert high(linear, zero)[1][13] == -5*q*q
    p0 = high(linear, zero)[-1]
    sigma = high(linear, one)[-1]-p0
    assert linear == (441-1280*q*q)/280
    assert sigma == 3*(1280*q*q-91)/280
    cstar, wstar, _, _, _, phi_star = high(5*one/4, zero)
    tau = series(wstar, cstar, 7)
    assert (tau[6], tau[7]) == (-35*one/16, 15*one/16)
    assert phi_star == (-14080*q*q-1347)/2048
    assert (-14080*one*91/1280-1347)/2048 == -587*one/512
    c,W,H,a2,a1,phi = high(linear,-p0/sigma)
    assert phi == 0
    mean = add(W[:13][::-1],scale(q*q/2,H[:5][::-1]))
    c = c[::-1]
    Y = [zero]*32+[one]
    quartic = [zero,-3*one/2,-3*one/2,zero,one]
    def low(r):
        m=add(mean,[r])
        u=add(scale(q,c),scale(r/q,quartic),scale(1/q,[zero,a1,a2]))
        d=add(m,u)
        n=add(Y,multiply(c,add(scale(-1,multiply(m,m,24)),multiply(u,u,24)),32))
        g=remainder(multiply(c,u,16),d)
        assert g[11]==10*q
        n=remainder(n,d)
        n=add(n,scale(-n[11]/g[11],g))
        n=add(n,scale(-n[8],c))
        return [n[i] for i in (9,7,6,5,3)]
    samples=[low(i*one) for i in (0,1,-1,2,3)]
    ctx=fmpq_mpoly_ctx.get(("w","r"))
    w,r=ctx.gens()
    def lift(p):
        return sum((int(v.numerator)*w**i[0]/int(v.denominator)
                    for i,v in p.items()),ctx.constant(0))
    rows=[]
    for a,b,c,d,check in zip(*samples):
        quadratic=(b+c)/2-a
        cubic=(d-4*quadratic-b+c-a)/6
        coeffs=[a,b-a-quadratic-cubic,quadratic,cubic]
        assert sum(v*3**i for i,v in enumerate(coeffs))==check
        den=F.ring.one
        for v in coeffs:
            den=den.lcm(v.denom)
        assert not (w**4*(1280*w*w-91)**3) % lift(den)
        rows.append(sum((lift(v.numer*den.exquo(v.denom))*r**i
                         for i,v in enumerate(coeffs)),ctx.constant(0)))
    assert [p.degrees() for p in rows] == [(16,2),(16,2),(16,3),(17,3),(17,3)]
    g=rows[0].resultant(rows[1],1)
    for p in rows[2:]:
        g=g.gcd(rows[0].resultant(p,1))
    expected = w**2*(1280*w*w-91)**6
    assert not g % expected and not expected % g
    corner = []
    for p in rows[:2]:
        terms=p.to_dict()
        k=min(i-j for i,j in terms)
        assert k == 0
        f = sum((v*r**j for (i,j),v in terms.items() if i-j==k),ctx.constant(0))
        assert f.degrees()[1] == 2
        corner.append(f)
    forms = [29487634841600*r*r-33906768193, 250644896153600*r*r+620152118211]
    for f, predicted in zip(corner, forms):
        assert not f % predicted and not predicted % f
    assert corner[0].resultant(corner[1],1).degrees() == (0,0)
    print("Five native rows: gcd of four resultants proportional to w^2(1280w^2-91)^6.")
    print("The zero-angle quadratics are disjoint; at the other guard T6=-35/16, T5=15/16.")


if __name__=="__main__":
    main()
