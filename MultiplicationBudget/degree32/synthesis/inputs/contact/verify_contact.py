"""Exact certificates for the two-contact reduction. Python 3, standard library."""

from fractions import Fraction as Q
from math import comb, factorial


def trim(p):
    a = list(p)
    while a and not a[-1]:
        a.pop()
    return a


def add(p, q):
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0)
                 for i in range(max(len(p), len(q)))])


def scale(p, c):
    return trim([c * x for x in p])


def mul(p, q):
    out = [0] * (len(p) + len(q))
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)


def power(p, n):
    out = [1]
    for _ in range(n):
        out = mul(out, p)
    return out


def div_monic(p, q):
    assert q[-1] == 1
    r = list(p)
    quotient = [0] * max(0, len(p) - len(q) + 1)
    for j in reversed(range(len(quotient))):
        quotient[j] = r[j + len(q) - 1]
        for k, c in enumerate(q):
            r[j + k] -= quotient[j] * c
    return trim(quotient), trim(r)


def deriv(p):
    return trim([i * p[i] for i in range(1, len(p))])


def evaluate(p, t):
    v = 0
    for c in reversed(p):
        v = v * t + c
    return v


def gcd_mod(p, q, prime):
    a, b = (trim([v % prime for v in f]) for f in (p, q))
    while b:
        inv = pow(b[-1], -1, prime)
        while a and len(a) >= len(b):
            offset = len(a) - len(b)
            c = a[-1] * inv % prime
            for k in range(len(b)):
                a[offset + k] = (a[offset + k] - c * b[k]) % prime
            a = trim(a)
        a, b = b, a
    return [(v * pow(a[-1], -1, prime)) % prime for v in a] if a else []


def normalized_jet(f):
    h = [0] * 3 + list(f[3:])
    return [h[3] if len(h) > 3 else 0, evaluate(h, 1), evaluate(deriv(h), 1)]


def det3(columns):
    (a, b, c), (d, e, f), (g, h, i) = columns
    return a * (e*i - f*h) - d * (b*i - c*h) + g * (b*f - c*e)


def reduced_output(f, prefix):
    columns = [normalized_jet(v) for v in prefix]
    det = det3(columns)
    assert det
    residual = add(f, scale(f[:3], -1))
    rhs = normalized_jet(f)
    for j, v in enumerate(prefix):
        c = Q(det3(columns[:j] + [rhs] + columns[j+1:]), det)
        residual = add(residual, scale(add(v, scale(v[:3], -1)), -c))
    quotient, rem = div_monic(residual, mul(power([0, 1], 4), power([-1, 1], 2)))
    assert not rem
    return quotient


SLICE_FACTOR = mul(power([0, 1], 4), power([-1, 1], 2))
HEADS = {
    'A': ((4, 3), (5, 3), (6, 6)),
    'B': ((4, 3), (5, 4), (6, 5)),
    'C': ((4, 3), (5, 5), (6, 4)),
}


def coefficient(p, j):
    return p[j] if j < len(p) else 0


def wires(chart, g, shape):
    """The 24 real shapes at fixed cubic coefficient g of the quartic head."""
    assert len(shape) == 24
    x = [0, 1]
    quartic = [0, 0, 0, g, 1]
    octic = mul(quartic, quartic)
    for degree, v in zip((6, 5, 3), shape[:3]):
        octic = add(octic, scale(power(x, degree), v))
    bank = [[1], x, power(x, 2), quartic, octic]
    cursor = 3
    for pair in HEADS[chart]:
        factors = []
        for head in pair:
            f = bank[head]
            for k in range(1, head):
                f = add(f, scale(bank[k], shape[cursor]))
                cursor += 1
            factors.append(f)
        bank.append(mul(*factors))
    assert cursor == len(shape) and bank[-1][-1] == 1 and bank[-1][31] == 8*g
    return bank


def projected(f, g):
    q, r = div_monic(f, SLICE_FACTOR)
    return [coefficient(q, i) for i in range(25)] + [
        coefficient(r, 5), coefficient(r, 3) - g*coefficient(r, 4)]


def determinant(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum((-1)**j * c * determinant([row[:j] + row[j+1:] for row in matrix[1:]])
               for j, c in enumerate(matrix[0]))


def gram(columns):
    return [[sum(x*y for x, y in zip(u, v)) for v in columns] for u in columns]


def records(bank, target):
    h, t, e, f = bank[4:]
    g = Q(target[25]-2, 8)
    assert f[31] == 8*g and len(target) == 27 and target[26] == 1
    cols = [projected(q, g) for q in (h, t, e)]
    qf, _ = div_monic(f, SLICE_FACTOR)
    assert qf[-2:] == target[-2:]
    rhs = [x-y for x, y in zip(target[:25]+[0, 0], projected(f, g))]
    pivots = [2, 6, len(e)-7]
    assert det3([[v[j] for j in pivots] for v in cols]) == 1
    d3, d4 = determinant(gram(cols)), determinant(gram(cols+[rhs]))
    assert d3 >= 1 and d4 >= 0
    rem = rhs[:]
    for v, j in reversed(list(zip(cols, pivots))):
        coeff = rem[j]
        rem = [a-coeff*b for a, b in zip(rem, v)]
    assert (d4 == 0) == (not any(rem))
    return d3, d4


def check_gram():
    x = [0, 1]
    q = mul(power(x, 2), power([-1, 1], 2))
    h = mul(q, add(q, power(x, 2)))
    t = mul(q, h)
    assert div_monic(h, SLICE_FACTOR) == ([2, -2, 1], [])
    for chart, e, f in [('A', mul(q, t), power(mul(q, t), 2)),
                        ('B', mul(h, t), mul(h, power(t, 2))),
                        ('C', power(t, 2), mul(h, power(t, 2)))]:
        bank = [[1], x, power(x, 2), q, h, t, e, f]
        target, rem = div_monic(add(f, h), SLICE_FACTOR)
        assert not rem
        assert all(projected(v, -2)[-2:] == [0, 0] for v in (h, t, e))
        d3, d4 = records(bank, target)
        assert d4 == 0 and target[25] == -14
        cubic = evaluate(deriv(deriv(deriv(add(f,h)))), Q(1,2))
        assert cubic == (Q(-25165911,8388608) if chart == 'A' else Q(-50332587,16777216))
        print(f'{chart} positive cofactor, rank-zero contact matrix: D3={d3}, D4={d4}, third derivative={cubic}')

        shape = [Q((7*j+3) % 11-5, 2) for j in range(24)]
        g = Q(1, 4)
        actual = wires(chart, g, shape)
        rational = add(power([1, 1], 26), [1])
        rational[25] = 8*g + 2
        d3, d4 = records(actual, rational)
        assert d4 > 0
        # Round-trip a whole six-contact polynomial through nonintegral circuit weights.
        prefix = actual[3:6]
        out = reduced_output(add(actual[7], scale(actual[6], Q(7, 3))), prefix)
        assert records(actual, out)[1] == 0
    print('All three 27-by-3 projections and exact Gram/rank tests passed.')


def main():
    x = [0, 1]
    g = [comb(31 - j, 3) for j in range(29)]
    g[0] -= 1240
    f = add(power(x, 32), [3255, -8960, 6944, 0, -1240])
    assert mul(power([-1, 1], 4), g) == f
    assert g[0] == 3255 and all(c > 0 for c in g)
    print('G(0), G(1), degree:', g[0], evaluate(g, 1), len(g) - 1)

    gp = deriv(g)
    for pair in [(g, gp), (gp, deriv(gp))]:
        assert pair[0][-1] % 101 and pair[1][-1] % 101
        assert gcd_mod(*pair, 101) == [1]
    print("mod 101: gcd(G,G') = gcd(G',G'') = 1")
    lo, hi = Q(-2), Q(-1)
    assert evaluate(gp, lo) < 0 < evaluate(gp, hi)
    print("G'(-2), G'(-1):", evaluate(gp, lo), evaluate(gp, hi))
    print('contact pairs for centered x^32+x^3 over C:', (len(gp)-1) * 29)

    # A rational six-contact lift with nonzero centroid and two distinct roots.
    a, b = Q(2), Q(-1)
    cofactor = add(power([1, 1, 1], 13), [1])
    divisor = mul(power([-a, 1], 4), power([-b, 1], 2))
    product = mul(divisor, cofactor)
    mu = -Q(product[31], 32)
    h = add(scale(power([-mu, 1], 4), Q(3, 7)), [2, -4, 1])
    p = add(product, h)
    quotient, remainder = div_monic(p, divisor)
    assert quotient == cofactor and remainder == h and h[3] == -4 * mu * h[4]
    print('rational lift: a, b, mu =', a, b, mu)

    q4 = [0, 0, 0, 1, 1]
    prefix = [q4, power(q4, 2), power(q4, 3)]
    assert det3([normalized_jet(v) for v in prefix]) == 112
    q32 = power(q4, 8)
    for k in (16, 20, 24):
        qk = power(q4, k // 4)
        base = reduced_output(q32, prefix)
        direction = reduced_output(qk, prefix)
        assert len(base) == 27 and base[-1] == 1
        assert len(direction) == k - 5 and direction[-1] == 1
        lam = Q(-5, 7)
        assert reduced_output(add(q32, scale(qk, lam)), prefix) == add(base, scale(direction, lam))
    print('uniform jet minor = 112; residual line direction degrees = 10, 14, 18')

    assert factorial(32) // factorial(26) == 652458240
    print('seven-contact obstruction: sixth derivative of x^32+x^6 = 652458240*x^26+720')
    check_gram()


if __name__ == '__main__':
    main()
