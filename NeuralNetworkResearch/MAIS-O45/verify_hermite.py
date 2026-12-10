"""Exact arithmetic replay of the univariate Hermite rule (requires SymPy)."""

from itertools import product
from math import prod

from sympy import Poly, QQ, Rational, Symbol, sign


def signature(matrix):
    """Return positive minus negative pivots under symmetric elimination."""
    work = [list(row) for row in matrix]
    result = 0
    while work:
        size = len(work)
        pivot = next((i for i in range(size) if work[i][i] != 0), None)
        if pivot is None:
            pair = next(
                ((i, j) for i in range(size) for j in range(i + 1, size) if work[i][j] != 0),
                None,
            )
            if pair is None:
                break
            pivot, other = pair
            for column in range(size):
                work[pivot][column] += work[other][column]
            for row in range(size):
                work[row][pivot] += work[row][other]
        order = [pivot, *(i for i in range(size) if i != pivot)]
        pivot_value = work[pivot][pivot]
        result += int(sign(pivot_value))
        work = [
            [work[i][j] - work[i][pivot] * work[pivot][j] / pivot_value for j in order[1:]]
            for i in order[1:]
        ]
    return result


def sign_test(pols, accepts):
    """Test whether the input Boolean combination holds at some real argument."""
    polys = [p.set_domain(QQ) for p in pols]
    if not polys:
        return accepts(())
    for end in (-1, 1):
        if accepts(tuple(0 if p.is_zero else int(sign(p.LC())) * end ** p.degree() for p in polys)):
            return True
    one = Poly(1, *polys[0].gens, domain=QQ)
    cutting = prod((p for p in polys if p.degree() > 0), start=one)
    if cutting.degree() == 0:
        return False
    raw = cutting * cutting.diff()
    square_free = raw.exquo(raw.gcd(raw.diff())).monic()
    degree = square_free.degree()
    variable = Poly(square_free.gen, square_free.gen, domain=QQ)
    coefficients = {
        -1: (0, Rational(-1, 2), Rational(1, 2)),
        0: (1, 0, -1),
        1: (0, Rational(1, 2), Rational(1, 2)),
    }
    powers = list(product(range(3), repeat=len(polys)))
    targets = [s for s in product((-1, 0, 1), repeat=len(polys)) if accepts(s)]
    if not targets:
        return False
    queries = {}
    for exponent in powers:
        remainder = prod((p**e for p, e in zip(polys, exponent)), start=one).rem(square_free)
        shifts = [remainder]
        for _ in range(3 * degree - 3):
            shifts.append((shifts[-1] * variable).rem(square_free))
        traces = [
            sum(shifts[index + k].nth(k) for k in range(degree))
            for index in range(2 * degree - 1)
        ]
        queries[exponent] = signature([[traces[i + j] for j in range(degree)] for i in range(degree)])
    return any(
        sum(
            queries[exponent] * prod(coefficients[s][e] for s, e in zip(target, exponent))
            for exponent in powers
        ) > 0
        for target in targets
    )


def replay():
    x = Symbol("x")

    def polys(*expressions):
        return [Poly(expression, x, domain=QQ) for expression in expressions]

    def has_zero(s):
        return s == (0,)
    assert sign_test(polys(x**2 - 2), has_zero)
    assert not sign_test(polys(x**2 + 1), has_zero)
    assert sign_test(polys((x**2 - 2) ** 2), has_zero)
    assert sign_test(polys(0), has_zero)
    assert not sign_test(polys(3), has_zero)
    assert sign_test(polys(x**2 - 2, x - 1, Rational(3, 2) - x), lambda s: s == (0, 1, 1))
    assert not sign_test(polys(x**2 - 2, x**2 - 3), lambda s: s == (0, 0))
    print("Seven O45 rational-coefficient sign cases passed.")

    # The balanced stationary polynomial in the existing O51 solver replay.
    balanced = x**7 - 7*x**6 + 21*x**5 + 115*x**4 - 328*x**3 - 993*x**2 - 19760*x + 971
    lower, upper = Rational(49, 1000), Rational(1, 20)
    assert sign_test(polys(balanced, x - lower, upper - x), lambda s: s == (0, 1, 1))
    # Two roots in the open interval would force a root of the derivative.
    assert not sign_test(polys(balanced.diff(x), x, 1 - x), lambda s: s == (0, 1, 1))
    print("O51 balanced stationary polynomial: exactly one root in (49/1000, 1/20).")


if __name__ == "__main__":
    replay()
