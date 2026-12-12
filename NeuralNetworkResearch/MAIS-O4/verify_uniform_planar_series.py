"""Exact checks for the uniform planar support and rounding formula."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, prod

import sympy as sp

from exact_support_loss import model_loss

R = sp.Rational


def pentagon_loss_per_activation(q):
    """Integrate a representative pentagon row over Q(sqrt(5))."""
    d = (sp.sqrt(5)-1)/4
    h, a = d+R(1,2), R(5,4)
    gram = (a, a*d, a*d, -a*h, -a*h)
    bias = -R(1,4)

    def support_term(support):
        degree = 2 + len(support)
        total = 0
        for count in range(len(support)+1):
            for vertex in combinations(support,count):
                z = sp.expand(bias+sum(gram[i] for i in vertex))
                if z <= 0:
                    continue
                error = z**degree
                if 0 in support:
                    error += z**degree/a
                if 0 in vertex:
                    error -= degree*z**(degree-1)
                total += (-1)**(len(support)-count)*error
        return 2*total/(factorial(degree)*prod(gram[i] for i in support))

    row = R(1,3)
    for size in range(1,6):
        weighted = sum(support_term(indices) for indices in combinations(range(5),size))
        row += q**(size-1)*(1-q)**(5-size)*weighted
    return 5*row


def check_uniform_bounds():
    q = sp.Symbol("q")
    four = ((Q(6,5),0), (0,1), (-Q(7,10),-Q(7,10)), (Q(17,20),-Q(17,20)))
    three_gram = [[1 if i == j else Q(-1,2) for j in range(3)] for i in range(3)]
    four_gram = [[a*x+b*y for x,y in four] for a,b in four]
    for r, limit in ((3,44),(4,272),(5,285)):
        if r == 5:
            profile = pentagon_loss_per_activation(q)
        else:
            G, biases = (three_gram, (0,0,0)) if r == 3 else (four_gram, (-Q(1,2),0,0,-Q(1,2)))
            samples = [(z, model_loss(G,biases,z)) for z in (Q(i,r) for i in range(r+1))]
            assert samples[0][1] == 0
            profile = sp.cancel(sp.interpolate(samples,q)/q)
        poly = sp.Poly(sp.expand(profile.subs(q,q/9)),q,extension=sp.sqrt(5))
        assert poly.degree() <= r-1
        for j in range(r):
            coefficient = sum(poly.nth(i)*R(comb(j,i),comb(r-1,i)) for i in range(j+1))
            assert sp.sign(sp.expand(R(limit,1000)-coefficient)) == 1
        print(f"{r} stored columns: all Bernstein coefficients below {limit}/1000")
    assert Q(48,50)**2/3 > Q(1,3)-Q(1,36) > Q(3,10)
    assert (Q(22,7)**2+2)/4 < 3


def check_angular_rounding():
    # Integrate the coupled floor roundings by partitioning the one common
    # uniform variable at every jump, so equal phases and endpoints are exact.
    for N in (1,2,3,8,17):
        for left, right in combinations([Q(i,13) for i in range(14)],2):
            values = (0, left, left, right, 1)
            cuts = sorted({Q(0),Q(1),*((-N*x) % 1 for x in values)})
            moments = [Q(0),Q(0)]
            for lo,hi in zip(cuts,cuts[1:]):
                sample = (lo+hi)/2
                rounded = [(N*x+sample)//1 for x in values]
                assert rounded[0] == 0 and rounded[-1] == N
                assert rounded == sorted(rounded) and rounded[1] == rounded[2]
                error = rounded[3]-rounded[1]-N*(right-left)
                for k in (1,2):
                    moments[k-1] += (hi-lo)*error**k
            assert moments[0] == 0 and moments[1] <= Q(1,4)

    for x,z,e in product((Q(0),Q(1,3),Q(1)),(Q(-2),Q(0),Q(1,2)),(Q(-3),Q(0),Q(3))):
        def risk(value):
            return (x-max(0,value))**2

        slope = 2*(z-x) if z>0 else Q(0)
        assert risk(z+e) <= risk(z)+slope*e+e*e
    print("Coupled rounding, coincident directions and both sides of a ReLU tie: PASS")


if __name__ == "__main__":
    check_uniform_bounds()
    check_angular_rounding()
