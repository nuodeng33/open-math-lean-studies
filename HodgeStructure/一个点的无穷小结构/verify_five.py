"""Five labelled slopes. Exact checks for the three examples in note 16.

Run with Python 3.10+ and no extra packages: python -B verify_five.py
The tests check the finite data. The dimension bounds and the lifting
argument in the note are mathematical proofs, not a search over quotients.
"""
from fractions import Fraction
from itertools import accumulate, combinations, permutations
from math import comb, factorial, prod


C15 = (342171, -34500, 50692, -141588, 58725)
C20 = (2, 4, 8, 16, -15)
C24 = (1, 2, 4, 8, 16)


def check_directions(c, expected):
    """The order labels matter, including when two of the six values agree."""
    sums = [0]
    for a in c:
        sums += [v + a for v in sums]
    assert len(sums) == len(set(sums)) == 32
    d = (-sum(c), *c)
    hist = [0] * 5
    for order in permutations(range(6)):
        partial = list(accumulate(d[j] for j in order[:-1]))
        assert all(partial)
        hist[sum(a*b < 0 for a, b in zip(partial, partial[1:]))] += 1
    assert sum(hist) == factorial(6) and hist[4] % 2 == 0
    nu = 1 + max(j for j, v in enumerate(hist) if v)
    rays = hist[4] // 2  # Projective solutions through order 4.
    assert hist == expected
    print(f"c={c}: 32 distinct sums, sign changes={hist}, nu={nu}, real V4={rays}")


def three_on_a_line():
    z = (5, 6, 20, -4, -9, -18)
    d = (-sum(C15), *C15)
    assert len(set(z)) == 6 and all(z)
    assert sum(z) == sum(Fraction(1, v) for v in z) == 0
    for v, b in zip(z, d):
        assert b * prod(v - y for y in z if y != v) == -479039400 * v**2
    moments = {j: sum(b * Fraction(v)**j for b, v in zip(d, z))
               for j in range(-4, 5)}
    assert {j for j in moments if moments[j]} == {-3, 3}
    # Rows parametrize t_i - t_0 = a_i*x + b_i*y.
    rows = [(v - z[0], Fraction(1, v) - Fraction(1, z[0])) for v in z[1:]]
    assert rows[0][0]*rows[1][1] != rows[0][1]*rows[1][0]

    def form(degree):
        # Coefficients of x^(degree-j) y^j.
        return [comb(degree, j) * sum(c * a**(degree-j) * b**j
                                      for c, (a, b) in zip(C15, rows))
                for j in range(degree + 1)]

    assert not any(form(1) + form(2))
    cubic = form(3)
    assert cubic == [moments[3], 0, 0, moments[-3]]
    assert form(4) == [-4 * (z[0]*a + Fraction(b, z[0]))
                       for a, b in zip(cubic + [0], [0] + cubic)]
    print("15: line verified, restricted cubic =", *cubic)


def two_orbits():
    # The map subtracts w5 from all six nodes and exchanges nodes 0 and 5.
    c = C20
    assert -sum(c) == c[-1] and sum(c) > 0
    assert sum(a > 0 for a in c) == 4 and sum(a < 0 for a in c) == 1
    axis = (1, 1, 1, 1, 2)

    def involution(w):
        return tuple(a - w[-1]*b for a, b in zip(w, axis))

    for j in range(5):
        v = tuple(int(i == j) for i in range(5))
        assert involution(involution(v)) == v
        assert (0, *involution(v)) == (0, *(a - v[-1] for a in v[:-1]), -v[-1])
    assert sum(a * b for a, b in zip(c, axis)) == 0
    assert sum(a * b*b for a, b in zip(c, axis)) != 0
    print("20: repeated augmented weight, real signature (3,1), common axis verified")


# Finite-field certificate. Coordinates always go from constant to leading.
P = 53
N = 12
MODULUS = (12, 1) + (0,) * (N - 2) + (1,)
ZERO = (0,) * N
ONE = (1,) + (0,) * (N - 1)
ALPHA = (0, 1) + (0,) * (N - 2)
Y = (3, 4, 35, 11, 3, 26, 41, 50, 47, 2, 30, 4, 43, 47, 13, 24,
     50, 2, 50, 34, 23, 13, 50, 10)
Z = (44, 30, 28, 0, 44, 50, 43, 31, 52, 49, 20, 25, 34, 23, 44, 36,
     50, 46, 37, 39, 40, 45, 44, 21)
SEEDS = (
    (12, (19, 47, 2, 39, 26, 39, 48, 28, 2, 11, 29, 46)),
    (4,  (6, 1, 10, 50, 34, 52, 43, 49, 31, 51, 39, 15)),
    (6,  (8, 31, 39, 10, 44, 18, 3, 37, 7, 21, 5, 29)),
    (2,  (50, 2, 30, 27, 13, 14, 12, 16, 42, 34, 15, 2)),
)


def add(x, y):
    return tuple((a+b) % P for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple((a-b) % P for a, b in zip(x, y, strict=True))


def scale(a, x):
    return tuple((a*b) % P for b in x)


def mul(x, y):
    z = [0] * (2*N - 1)
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                z[i+j] += a*b
    # alpha^12 = -alpha - 12.
    for j in range(2*N - 2, N - 1, -1):
        z[j-N] -= 12*z[j]
        z[j-N+1] -= z[j]
    return tuple(a % P for a in z[:N])


def power(x, k):
    out = ONE
    while k:
        if k & 1:
            out = mul(out, x)
        x = mul(x, x)
        k >>= 1
    return out


def evaluate(coeff, x):
    ans = ZERO
    for a in reversed(coeff):
        ans = add(mul(ans, x), scale(a, ONE))
    return ans


def gcd_degree(a, b):
    def trim(u):
        while u and not u[-1]:
            u.pop()
        return u
    a, b = trim(list(a)), trim(list(b))
    while b:
        inv = pow(b[-1], -1, P)
        while len(a) >= len(b):
            k, s = a[-1]*inv, len(a)-len(b)
            for i, c in enumerate(b):
                a[s+i] = (a[s+i] - k*c) % P
            trim(a)
        a, b = b, a
    return len(a) - 1


def check_field():
    assert P == 53 and N == 12 and evaluate(MODULUS, ALPHA) == ZERO
    assert power(ALPHA, P**N) == ALPHA
    for j in (N//2, N//3):
        assert gcd_degree(MODULUS, sub(power(ALPHA, P**j), ALPHA)) == 0


def get_points():
    assert sum(C24) < P and min(C24) > 0
    points = []
    for size, seed in SEEDS:
        x = seed
        for _ in range(size):
            y, z = evaluate(Y, x), evaluate(Z, x)
            u = scale(-pow(8, -1, P), add(add(x, scale(2, y)),
                                          add(scale(4, z), scale(16, ONE))))
            w = (x, y, z, u, ONE)
            for k in (1, 2, 3, 4):
                moment = ZERO
                for c, v in zip(C24, w):
                    moment = add(moment, scale(c, power(v, k)))
                assert moment == ZERO
            # det of d(p1,...,p4)/d(w1,...,w4) is 4! c1...c4 times
            # the Vandermonde of the first four coordinates.
            assert len(set(w)) == 5 and ZERO not in w
            assert (factorial(4)*prod(C24[:-1])) % P
            points.append((x, y, z))
            x = power(x, P)
        assert x == seed
    assert len(points) == len({v[0] for v in points}) == 24
    return points


def difference(v, u):
    return tuple(sub(a, b) for a, b in zip(v, u))


def cross(x, y):
    return tuple(sub(mul(x[i], y[j]), mul(x[j], y[i]))
                 for i, j in ((1, 2), (2, 0), (0, 1)))


def dot(x, y):
    return add(add(mul(x[0], y[0]), mul(x[1], y[1])), mul(x[2], y[2]))


def no_four_on_a_plane():
    check_field()
    points = get_points()
    count, certificate = 0, ONE
    for i, j, k in combinations(range(24), 3):
        v = points[i]
        normal = cross(difference(points[j], v), difference(points[k], v))
        for t in range(k+1, 24):
            det = dot(normal, difference(points[t], v))
            assert det != ZERO
            certificate = mul(certificate, mul(det, det))
            count += 1
    assert count == comb(24, 4) and certificate == scale(29, ONE)
    print(f"24: F_53^12, 24 simple points, {count} nonzero minors, squared product = 29")


def main():
    check_directions(C15, [240, 248, 184, 40, 8])
    check_directions(C20, [240, 288, 144, 48, 0])
    check_directions(C24, [240, 480, 0, 0, 0])
    three_on_a_line()
    two_orbits()
    no_four_on_a_plane()
    print("PASS: all three certificates, no floating-point calculations.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
