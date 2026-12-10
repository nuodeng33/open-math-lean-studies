"""Exact conditional cube moments for rational tied ReLU models."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


def positive_part_moment(coefficients, bias, power):
    coefficients = tuple(Q(g) for g in coefficients if g)
    return sum(
        sign * max(Q(0), vertex)**(power+len(coefficients))
        for sign, vertex, _ in vertices(coefficients, Q(bias))
    ) / normalization(coefficients, power)


def vertices(coefficients, bias):
    for mask in product((0, 1), repeat=len(coefficients)):
        vertex = bias+sum(g*endpoint for g, endpoint in zip(coefficients, mask))
        sign = (-1)**(len(coefficients)-sum(mask))
        yield sign, vertex, mask


def normalization(coefficients, power):
    degree = power+len(coefficients)
    return Q(factorial(degree), factorial(power))*prod(coefficients)


def conditional_output(coefficients, bias, target):
    """Return the square moment and twice the target-output moment.

    The coefficients are indexed by continuously sampled features in the
    conditional support. Use target=None if the target is inactive.
    """
    active = tuple((i, Q(g)) for i, g in enumerate(coefficients) if g)
    indices = tuple(i for i, _ in active)
    weights = tuple(g for _, g in active)
    degree = 2+len(weights)
    denominator = normalization(weights, 2)
    if target is None or target not in indices:
        square = positive_part_moment(weights, bias, 2)
        cross = Q(0) if target is None else positive_part_moment(weights, bias, 1)
        return square, cross

    own = indices.index(target)
    numerator, partial = Q(0), Q(0)
    for sign, vertex, mask in vertices(weights, Q(bias)):
        if vertex > 0:
            numerator += sign*vertex**degree
            if mask[own]:
                partial += sign*degree*vertex**(degree-1)
    square = numerator/denominator
    return square, partial/denominator-square/weights[own]


def model_loss(gram, biases, q):
    """Evaluate loss exactly, including supports with zero Gram entries."""
    q = Q(q)
    m = len(biases)
    result = m*q/3
    for mask in product((0, 1), repeat=m):
        support = tuple(i for i, present in enumerate(mask) if present)
        weight = q**len(support)*(1-q)**(m-len(support))
        if not weight:
            continue
        for i, (row, bias) in enumerate(zip(gram, biases)):
            target = support.index(i) if mask[i] else None
            square, cross = conditional_output(tuple(row[j] for j in support), bias, target)
            result += weight*(square-cross)
    return result


def affine_simplex_loss(n, m, q):
    q = Q(q)
    S, mean, own = 1-q, q/2, Q(n, n+1)
    v = q/3-q*q/4
    intercept = -mean
    weight = Q(1, n+1)

    def tail(power):
        return sum(
            comb(n, ell)*q**ell*S**(n-ell)
            * positive_part_moment((weight,)*ell, intercept, power)
            for ell in range(n+1)
        )

    return (m-n)*v-(n+1)*(S*tail(2)+q*(own+1)*tail(3)/(3*own*own))


def check_exact_losses():
    for q in (Q(1,20), Q(1,2), Q(2,3), Q(4,5), Q(2999,3000), Q(1)):
        S, mean, v = 1-q, q/2, q/3-q*q/4
        pure = ((1,0,0), (0,1,0), (0,0,0))
        assert model_loss(pure, (0,0,mean), q) == v
        t = (8-5*q)/(8-6*q)
        pair = ((t,-t), (-t,t))
        assert model_loss(pair, (0,0), q) == q*q/3-q**3/(24*(4-3*q))
        for n in range(2,6):
            m = n+2
            projection = tuple(
                tuple(Q(int(i==j))-Q(1,n+1) if max(i,j)<=n else 0 for j in range(m))
                for i in range(m)
            )
            exact = affine_simplex_loss(n, m, q)
            assert model_loss(projection, (mean,)*m, q) == exact
            saving = (n+1)*(S+q/16)*(q/16)**n*(Q(7*n,8*(n+1))-mean)**2
            assert exact <= (m-n)*v-saving < (m-n)*v
        if q >= Q(2,3):
            d0 = 2-3*q/2
            assert affine_simplex_loss(2, 3, q) == v-S*q*q*d0**4/36-q**3*d0**5/144


if __name__ == "__main__":
    check_exact_losses()
    print("exact support losses: pure storage, zero-bias pairs, and affine simplexes passed")
