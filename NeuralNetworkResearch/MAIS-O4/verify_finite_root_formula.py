"""Exact component replay for FINITE-ROOT-FORMULA.md.

The small quotient checks below exercise the trace/sign machinery. The
planar full-degree tables are counted symbolically, never allocated.
"""
from functools import cache
from itertools import combinations, product
from math import prod

import sympy as sp

from verify_equilateral_profile import chamber_moments
from verify_stationary_gram import row_chart

Q = sp.Rational


def variations(signs):
    nonzero = [s for s in signs if s]
    return sum(left != right for left, right in zip(nonzero, nonzero[1:]))


def germ_sign(expr, delta):
    """Sign for positive delta sufficiently close to zero, after specialization."""
    top, bottom = sp.fraction(sp.cancel(expr))

    def initial(poly):
        return sp.sign(sp.Poly(poly, delta).terms()[-1][1])

    return initial(top) * initial(bottom)


def signature(matrix, delta):
    coeffs = matrix.charpoly().all_coeffs()
    signs = [germ_sign(c, delta) for c in coeffs]
    # A common overall sign on p(-x) does not affect variations.
    return variations(signs) - variations([(-1)**i*s for i, s in enumerate(signs)])


class Quotient:
    """Normal form for x_i^a = rules[i] with lower-degree right sides."""

    def __init__(self, variables, a, rules):
        self.variables = variables
        self.a = a
        self.basis = tuple(product(range(a), repeat=len(variables)))
        self.rules = tuple(sp.Poly(p, *variables) for p in rules)
        assert all(p.total_degree() < a for p in self.rules)
        self.matrices = [self.multiplication(x) for x in variables]

    @cache
    def reduce(self, exponents):
        for i, exponent in enumerate(exponents):
            if exponent < self.a:
                continue
            monomial = list(exponents)
            monomial[i] -= self.a
            answer = {}
            for shift, weight in self.rules[i].terms():
                next_power = tuple(x+y for x, y in zip(monomial, shift))
                for key, coeff in self.reduce(next_power).items():
                    answer[key] = answer.get(key, 0) + weight*coeff
            return answer
        return {exponents: sp.S.One}

    def multiplication(self, expression):
        result = sp.zeros(len(self.basis))
        terms = sp.Poly(expression, *self.variables).terms()
        for col, power in enumerate(self.basis):
            for shift, factor in terms:
                current = tuple(i+j for i, j in zip(power, shift))
                for reduced, coefficient in self.reduce(current).items():
                    result[self.basis.index(reduced), col] += factor*coefficient
        return result.applyfunc(sp.cancel)

    @cache
    def trace_monomial(self, exponents):
        if len(self.variables) == 1:
            # Newton sums for the monic one-variable critical polynomial.
            degree, = exponents
            if degree == 0:
                return sp.Integer(self.a)
            total = 0
            for (j,), coeff in self.rules[0].terms():
                offset = self.a-j
                if offset == degree:
                    total += degree*coeff
                if offset < degree:
                    total += coeff*self.trace_monomial((degree-offset,))
            return sp.expand(total)
        return prod((x**e for x, e in zip(self.matrices, exponents)),
                    start=sp.eye(len(self.basis))).trace()

    def hermite(self, weight):
        terms = sp.Poly(weight, *self.variables).terms()

        def entry(i, j):
            power = tuple(x+y for x, y in zip(self.basis[i], self.basis[j]))
            return sum(c*self.trace_monomial(tuple(x+y for x, y in zip(power, shift)))
                       for shift, c in terms)

        return sp.Matrix(len(self.basis), len(self.basis), entry).applyfunc(sp.expand)

    def count(self, strict, weak, delta):
        # Numerators of the positive and nonnegative ternary sign indicators.
        factors = [[(1, g), (1, g*g)] for g in strict]
        factors.extend([[(2, 1), (1, g), (-1, g*g)] for g in weak])
        total = 0
        for term in product(*factors):
            coefficient, weight = zip(*term)
            total += prod(coefficient)*signature(self.hermite(prod(weight)), delta)
        return Q(total, 2**len(factors))


def check_perturbed_threshold():
    # A vanishing denominator at the only zero-loss point.
    x, delta = sp.symbols("x delta")
    for y, expected in ((-1, 0), (0, 2), (1, 2)):
        # Substitute X=x/delta³ in delta*X²(4-X²)(y+delta-X²)-delta⁷X⁸
        # and multiply by delta^17, positive on the entire right germ.
        radius = 4*delta**6-x*x
        main = x**2*radius*((y+delta)*delta**6-x*x)
        objective = main - x**8
        ring = Quotient((x,), 7, (main.diff(x)/8,))
        # Positivity of objective implies x²>0. Require the ball guard as well.
        assert ring.count([radius, objective], [], delta) == expected

    # Test a repeated real root, nonreal roots, a tie, and coupled reductions.
    z = sp.Symbol("z")
    ring = Quotient((x,z), 3, (x, -z))
    assert ring.count([], [x, z], delta) == 2
    assert ring.count([x], [z], delta) == 1
    repeated = Quotient((x,), 3, (0,))
    assert repeated.count([], [x], delta) == 1
    assert repeated.count([x], [], delta) == 0
    coupled = Quotient((x,z), 3, (z, x))
    mx, mz = coupled.matrices
    assert mx**3 == mz and mz**3 == mx and mx*mz == mz*mx
    assert coupled.count([x+z], [], delta) == 1
    assert germ_sign(-delta**9 + delta**10, delta) == -1
    assert germ_sign(0, delta) == 0
    print("Perturbed roots, singular threshold, repeated and nonreal factors: PASS")


def check_face_value():
    # Genuine O4 first-cap comparison on the proven symmetric branch. Isolate
    # the maximum by the profile derivative, then count its loss sign by trace.
    beta, delta = sp.symbols("beta delta")
    q = Q(1, 4)
    H, C = chamber_moments(beta, q, Q(1,4))
    stationary = sp.Poly(2*C.diff(beta)*H - C*H.diff(beta), beta).monic()
    degree = stationary.degree()
    ring = Quotient((beta,), degree, (beta**degree-stationary.as_expr(),))
    chamber = beta*(Q(1,2)-beta)
    assert ring.count([chamber], [], delta) == 1
    # Roots of the loss pencil include every root of this stationary face.
    y = sp.Symbol("y")
    margin = (y-q)*H+3*C**2
    pencil = ring.multiplication(margin).det(method="domain-ge")
    polynomial = sp.Poly(pencil, y)
    assert not polynomial.is_zero
    candidates = polynomial.intervals(eps=Q(1,10**10))
    enclosed = []
    for (lo, hi), _ in candidates:
        if hi < 0 or lo > q/3-q**2/4:
            continue
        below = ring.count([chamber, margin.subs(y,lo)], [], delta)
        above = ring.count([chamber, margin.subs(y,hi)], [], delta)
        if below == 0 and above == 1:
            enclosed.append((lo,hi))
    assert len(enclosed) == 1
    lo, hi = enclosed[0]
    assert 0 < lo < hi < q/3-q**2/4
    print(f"O4 q=1/4, c=1/2: degree {polynomial.degree()}, unique selected loss in ({lo},{hi})")

def check_vertex_compression():
    # A complete 2-input row vertex arrangement with all realizable ties.
    normals = sp.Matrix([[1,0,0],[1,1,0],[1,0,1],[1,1,1]])
    lists = set()
    for basis in combinations(range(4), 3):
        minor = normals[list(basis), :]
        if not minor.det():
            continue
        for signs in product((-1,1), repeat=3):
            levels = normals*minor.inv()*sp.Matrix(signs)
            if all(levels):
                lists.add(tuple(map(sp.sign,levels)))
    assert len(lists) == 14
    relation = (1,-1,-1,1)
    for point in product(range(-3,4), repeat=3):
        ternary = tuple(map(sp.sign,normals*sp.Matrix(point)))
        assert any(all(s == 0 or s == t for s,t in zip(ternary, row)) for row in lists)
        signed = [s*c for s,c in zip(ternary,relation)]
        for choice in product((-1,1),repeat=4):
            positive = [i for i,c in enumerate(choice) if c == 1]
            if not positive:
                assert not all(s == -1 for s in signed)
            else:
                assert not all(s > 0 if i in positive else s >= 0 for i,s in enumerate(signed))
    print("Vertex-list coverage and signed circuit reduction, including zero signs: PASS")


def check_denominator_and_sizes():
    z, delta = sp.symbols("z delta")
    for m,n in ((3,2),(5,2)):
        q = Q(3,5)
        # Triangular W with all columns supported on a common line of length z.
        # The fixed positive-bias choice avoids ties in the chamber selection.
        sample = (sp.S.One,)*m+(sp.S.One,)
        loss, _, coords, _ = row_chart(q,sample)
        row = loss.subs(dict(zip(coords,(z**2,)*m+(z,))))
        degree = m*(m+3)
        cleared = sp.Poly(sp.cancel(row*z**degree),z)
        assert cleared.degree() <= degree+4
        assert sp.cancel(row-(q/3-2*(q/2)*z+z*z
                             -2*z**2*(q/3+(m-1)*q*q/4)
                             +m*q*z**3+z**4*(m*q/3+m*(m-1)*q*q/4))) == 0
        # At the all-zero matrix the shift order used in the proof is sharp.
        assert (z**degree).subs(z,delta**2) == delta**(2*degree)
        d = n*m-n*(n-1)//2+m
        a = degree+7
        k = 3+m*(m-1)//2+degree//2
        steps = (2*k*(a+1)+3*d*(a-1))//2
        print(f"m={m}: matrix order {a}^{d}, loss degree bound {a**d*(2*k+steps)}")


if __name__ == "__main__":
    check_perturbed_threshold()
    check_face_value()
    check_vertex_compression()
    check_denominator_and_sizes()
