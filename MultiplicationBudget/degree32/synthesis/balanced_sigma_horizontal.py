"""Characteristic-zero projection at u=infinity and the q=0 boundary at b=2."""
from itertools import permutations

from flint import fmpq_mpoly_ctx

from balanced_pade_axes import coefficients
from balanced_sigma_general_projection import projections
from balanced_unit_sigma_axes import axes


def zero_half_difference():
    """At b=2, the sigma-zero cubic and the limiting high gaps exclude q=0."""
    table, high = coefficients()
    ring = fmpq_mpoly_ctx.get(("s", "u"))
    s, u = ring.gens()

    def in_shape_chart(f):
        terms = f.subs({0: 2, 4: 0}).to_dict()
        return sum((c*s**j*u**k*(15*s/4-u)**l
                    for (i,j,k,l,t),c in terms.items()),ring.constant(0))

    _,_,poly,*_ = axes(None)
    phi = ring.from_dict({(e[3],e[4]):c for e,c in poly.subs({2:2}).to_dict().items()})
    gap13, gap14, gap15 = map(in_shape_chart,high[:3])
    # v W14* - u W15* is independent of the unknown octic constant.
    cross = (15*s/4-u)*gap14-u*gap15
    common = phi.resultant(gap13,1).gcd(phi.resultant(cross,1))
    common = common.gcd(gap13.resultant(cross,1))
    assert common == 1
    assert phi.subs({0:0,1:0}) == -ring.constant(325)/192
    print("At b=2 two gaps cannot vanish together, and q=0 has no limiting high solution.")


def degree_certificate():
    """Recover only the first nonzero coefficient of the rank-six norm at infinity."""
    _, eq, phi, f = projections(None, element=True)
    ring = fmpq_mpoly_ctx.get(("q","s","t","b"))
    q,s,t,b = ring.gens()
    zero = ring.constant(0)

    def place(g, degree):
        terms = {}
        for (i,j,k,l,a,x),c in g.to_dict().items():
            assert not a and not x and degree >= i+j+k
            terms[i,j,degree-i-j-k,l] = c
        return ring.from_dict(terms)

    d = max(sum(e[:3]) for e in f.to_dict())
    assert d == 87 and f.degrees()[0] == 1
    ff, cubic, quadratic = place(f,d), place(phi,3), place(eq,2)
    precision = t**5

    def reduce(g):
        return (((g % precision) % quadratic) % cubic) % precision

    ff %= precision
    even, odd = ff.subs({0:0}), ff.derivative(0)
    pair_norm = reduce(even**2 + quadratic.subs({0:0}) * ((odd**2) % precision))

    def coeff(g,i):
        return ring.from_dict({(0,0,k,l):c for (p,j,k,l),c in g.to_dict().items() if j==i})

    columns = [reduce(pair_norm*s**j) for j in range(3)]
    norm = zero
    for perm in permutations(range(3)):
        inversions = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1,3))
        term = ring.constant((-1)**inversions)
        for i,j in enumerate(perm):
            term = term * coeff(columns[j],i) % precision
        norm += term
    assert set(norm.to_dict()) == {(0,0,4,2)}
    prime=8101
    c=norm.to_dict()[(0,0,4,2)]
    assert int(c.numerator)%prime and int(c.denominator)%prime
    assert all(int(k.denominator)%prime for g in (eq,phi,f) for k in g.to_dict().values())
    print("Degree in u is 6*87 - 4 = 518. Leading coefficient is a nonzero rational times b^2.")


if __name__ == "__main__":
    zero_half_difference()
    degree_certificate()
