"""Real root count and Galois permutations of the verified 198-point slice."""
from flint import fmpz_poly
from even_axis_trigonal_pair import scalar_part


def variation(poly):
    signs = [c > 0 for c in poly.coeffs() if c]
    return sum(left != right for left, right in zip(signs, signs[1:]))


def positive_roots(poly):
    # Both fractional linear maps preserve (0,infty). Their images are the
    # complementary intervals (0,1) and (1,infty) with boundary 1 checked below.
    def above_one(f):
        h = f(fmpz_poly([1, 2]))
        return h // h.content()

    def reverse(f):
        return fmpz_poly(f.coeffs()[::-1])

    nodes = 0
    roots = 0
    stack = [poly]
    while stack:
        f = stack.pop()
        nodes += 1
        assert f[0] and f(1)
        changes = variation(f)
        if changes <= 1:
            roots += changes
        else:
            stack.extend([above_one(f), reverse(above_one(reverse(f)))])
        assert nodes <= 50
    return roots, nodes


def verify(poly):
    assert poly.degree() == 198 and poly.gcd(poly.derivative()).degree() == 0
    positive, pos_nodes = positive_roots(poly)
    negative, neg_nodes = positive_roots(poly(fmpz_poly([0,-1])))
    assert (positive, negative, pos_nodes+neg_nodes) == (3,11,50)
    cycle_types = {
        97: [1,1,4,38,61,93],
        101: [1,17,48,132],
        109: [1,8,9,13,18,149],
        113: [3,8,8,70,109],
        197: [1,2,15,21,159],
    }
    from flint import nmod_poly
    possible = set(range(199))
    for prime, expected in cycle_types.items():
        g = nmod_poly(list(map(int, poly.coeffs())),prime)
        assert g.degree()==198 and g.gcd(g.derivative()).degree()==0
        degrees=sorted(f.degree() for f,_ in g.factor()[1])
        assert degrees==expected
        sums={0}
        for degree in degrees:
            sums |= {i+degree for i in sums}
        possible &= sums
    assert possible == {0,198}
    print("Exactly 3 positive and 11 negative real roots. The five Frobenius types force S198.")


if __name__=="__main__":
    verify(scalar_part(None)[-1])
