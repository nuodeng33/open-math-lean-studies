"""Exact universal five-pivot chart with integral Q, u and j. No inverses of these three."""
from flint import nmod_mpoly_ctx
from even_axis_binary_annulus import annulus
from even_axis_weight_64 import Laurent


def check():
    polynomials = annulus()
    residual_ring = nmod_mpoly_ctx.get(polynomials[0].context().names(), 2)
    residual = [
        residual_ring.from_dict({m: int(v) % 2 for m, v in row.to_dict().items()})
        for row in polynomials
    ]
    _, _, B, A, *_ = residual_ring.gens()
    # Variables of the integral chart: j,c1,B,a,u,E,l,h,s1,k.
    pivots = [(3, 7, B), (5, 1, A**2), (2, 8, B), (1, 9, B), (7, 6, B**2)]
    for index, (row, column, slope) in enumerate(pivots):
        assert residual[row].degrees()[column] == 1
        assert residual[row].derivative(column) == slope
        assert all(residual[row].degrees()[j] <= 0 for _, j, _ in pivots[index + 1:])

    W = Laurent(('a','b','u','q','j'), 16)
    a, b, u, q, j, ia, ib, *_ = W.ring.gens()
    zero = W.ring.constant(0)
    point = [j, zero, b, a, u, q-1, zero, zero, zero, zero]
    inverse_pivots = [ib, ia**2, ib, ib, ib**2]
    for bit in range(4):
        for (row, column, _), inv in zip(pivots, inverse_pivots):
            err = W.bit(W.eval(polynomials[row], point), bit)
            point[column] += 2**bit * W.bit(W.red(inv*err), 0)
        assert all(not W.bit(W.eval(polynomials[i], point), bit) for i, _, _ in pivots)
    f0, f4, f6, f8, f9 = [W.eval(polynomials[i], point) for i in (0,4,6,8,9)]
    delta = W.red(f9-f8)
    assert all(all(not any(m[7:]) for m in obj.to_dict())
               for obj in point + [f0,f4,f6,f8,f9])
    square = (b-a)**2
    x = b-a
    w = j-a*(b+1)
    multiplier = W.red(((a**7+a**6*x)*u + a**3*x + a**2*b*q)*ia**4)
    assert W.bit(f8, 0) == W.bit(W.red(a**6*ib*u*w), 0)
    # bit(p, k) checks divisibility by 2**k before reduction.
    leading_delta = W.bit(delta, 2)
    assert not W.bit(W.red(leading_delta-a**2*square-multiplier*f8), 0)
    second = W.bit(W.red(f6-f4-b*q*f0), 1).subs({2:0, 3:0})
    assert second == W.bit(W.red(a*a*(a*a+a*b+a+b*b+j)), 0)

    # Exact section b=a, j=a(a+1), q=u=0; M=0 and x=0 identically.
    target = nmod_mpoly_ctx.get(('a',), 16)
    value = target.gens()[0]
    terms = [(int(m[0]+m[1]-m[5]-m[6]), int(m[4]), int(c))
             for m,c in delta.to_dict().items() if not m[2] and not m[3]]
    shift = min(i+p for i,p,_ in terms)
    cleared = sum((target.constant(c%16)*value**(i+p-shift)*(value+1)**p
                   for i,p,c in terms), target.constant(0))
    assert all(int(c)%8 == 0 for c in cleared.to_dict().values())
    assert {int(m[0])+shift for m,c in cleared.to_dict().items()
            if int(c)//8%2} == {2,3,4}
    print('Five unit pivots recover the discarded coordinates modulo 16.')
    print('At u=Q=0 the terminal residue is a^2(a^2+a+1), including a=1.')


if __name__ == '__main__':
    check()
