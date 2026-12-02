"""Exact high constraints and a degree-stable mod-65521 gcd for the two signs."""
from itertools import permutations
from math import prod

from flint import fmpq_mpoly_ctx, nmod_mpoly_ctx, nmod_poly
from balanced_pade_boundary import divide_units, resultant_upper, substitute_numerator
from balanced_pade_high_curve import high_curve, low_rows


def input_rows():
    gaps, high, curve = high_curve()
    ring = curve.context()
    b, s, u, v, t = ring.gens()
    zero, one = ring.constant(0), ring.constant(1)
    h, tau = low_rows(ring, ring.gens(), [zero]*4, one/2, one/3)

    def product(a, b1, i, j):
        return a*b1*(b if i % 2 and j % 2 else 1)

    # 2 C tau' + 3 C' tau = 0 in the deficit variable.
    octic = [one]
    for n in range(1,9):
        cross = sum(((2*n+i)*product(octic[i],tau[n-i],i,n-i)
                     for i in range(1,n)),zero)
        octic.append(-(2*n*tau[n]+cross)/(3*n))
    assert octic[:6] == [one,zero,one,one,s,5*one/2] and octic[8] == t
    W = [sum((product(octic[i],tau[n-i],i,n-i) for i in range(min(n,8)+1)),zero)
         for n in range(18)]
    assert [W[i] for i in (13,14,15,17)] == gaps
    monic = octic[::-1]
    mean = W[:13][::-1]

    def selected_remainder(poly):
        rem = list(poly)
        for i in reversed(range(len(rem)-8)):
            top = rem.pop()
            for j in range(8):
                rem[i+j] -= product(top,monic[j],i,j)
        return [rem[j] for j in (7,6,5,3)]

    rhs = selected_remainder([zero]*32+[one])
    cols = [selected_remainder([zero]*i +
            [product(one,value,i,j) for j,value in enumerate(mean)]) for i in (4,2,1,0)]

    def det(matrix):
        val = zero
        for p in permutations(range(4)):
            swaps = sum(i>j for k,i in enumerate(p) for j in p[k+1:])
            val += (-1)**swaps * prod(col[j] for col,j in zip(matrix,p))
        return val

    delta = det(cols)
    numerators = [det(cols[:j]+[rhs]+cols[j+1:]) for j in range(3)]
    d = -h[0]/2
    D = -(tau[9]+tau[7]+tau[6])+5*(u+v)/2
    H = h[3]-h[2]-h[1]+(2*s-2)*d
    return gaps,high,curve,delta,numerators,2*W[16],D,H


def pair_constraints():
    gaps,high,curve,delta,numerators,top,D,H = input_rows()
    ring = curve.context()
    b,s,u,v,t = ring.gens()
    plane = fmpq_mpoly_ctx.get(('b','s','u'))
    bb,ss,uu = plane.gens()

    def embed(f):
        assert not any(f.degrees()[3:])
        return plane.from_dict({e[:3]:c for e,c in f.to_dict().items()})

    vn = -3*gaps[0].subs({3:0})
    r14 = substitute_numerator(ring,gaps[1],3,vn/3,u/3)
    assert r14.derivative(4) == -u**3/18
    vn, tn = embed(vn), embed(18*r14.subs({4:0}))

    # Pair (P,k) denotes P/u^k. Arrange powers before adding Cramer numerators.
    def weight(p):
        return max(e[3]+3*e[4] for e in p.to_dict())

    def numerator(p,k):
        groups = {}
        for e,c in p.to_dict().items():
            j,l = e[3:]
            groups.setdefault((j,l),{})[e[0],e[1],e[2]+k-j-3*l] = c
        return sum((plane.from_dict(g)*vn**j*tn**l for (j,l),g in groups.items()),plane.constant(0))

    def scaled(p):
        k = weight(p)
        return numerator(p,k),k

    def add(*terms):
        k = max(i for p,i in terms)
        return sum((p*uu**(k-i) for p,i in terms),plane.constant(0)),k

    n = max(map(weight,numerators))
    n4,n2,n1 = (numerator(p,n) for p in numerators)
    rnum,tnum = 5*n4/2-n2,5*n4/2-n1
    first = (rnum-2*n4)*(tnum-2*n4)+n4**2
    det_num,dk = scaled(delta)
    top_num,tk = scaled(top)
    power,pk = add((n4,n),(-top_num*det_num,tk+dk))
    dnum,ds = scaled(D)
    mix,mk = add((dnum*n4,ds+n),(-2*vn*rnum,1+n),(-2*uu*tnum,n))
    hnum,hs = scaled(H)
    second,_ = add((power*mix,pk+mk),(hnum*n4*det_num,hs+n+dk))
    f0,g = embed(high[0]),embed(curve)
    return g,[divide_units(f0.resultant(divide_units(p,[uu]),0),[uu,2*ss+3])
              for p in (first,second)]


def main():
    curve,planes = pair_constraints()
    assert [p.degrees() for p in planes] == [(0,145,105),(0,152,111)]
    prime = 65521
    ctx = nmod_mpoly_ctx.get(('s','u'),prime)

    def reduce_poly(p):
        out = ctx.from_dict({(e[1],e[2]): int(c.numerator)*pow(int(c.denominator),-1,prime)%prime
                            for e,c in p.to_dict().items()})
        assert out.degrees() == p.degrees()[1:]
        return out

    bounds = [resultant_upper(curve,p) for p in planes]
    g = reduce_poly(curve)
    polynomials = [g.resultant(reduce_poly(p),1) for p in planes]
    assert bounds == [2588,2704]
    assert [p.degrees() for p in polynomials] == [(n,0) for n in bounds]
    factor = polynomials[0].gcd(polynomials[1])
    _,parts = factor.factor()
    assert len(parts)==1 and parts[0][1]==4
    f = parts[0][0]
    quad = nmod_poly([59787,3,1],prime)
    assert f == ctx.gen(0)**2+3*ctx.gen(0)+59787
    assert quad.factor()[1] == [(quad,1)]
    print("Exact plane bidegrees (145,105), (152,111).")
    print("Both projected degrees are preserved mod 65521:", bounds)
    print("Common reduction is (s^2+3s+59787)^4, with irreducible quadratic.")


if __name__ == "__main__":
    main()
