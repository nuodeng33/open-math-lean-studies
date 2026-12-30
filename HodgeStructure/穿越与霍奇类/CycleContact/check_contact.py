"""Exact local checks for the contact criteria. Python 3.9+, no dependencies."""

from math import comb, gcd, isqrt


def multiply(a, b, cap, mod):
    result = [0] * cap
    for i, x in enumerate(a[:cap]):
        if x:
            for j, y in enumerate(b[:cap-i]):
                if y:
                    result[i+j] += x*y
    return [x % mod for x in result]


def rows(f, g, r, cap, mod):
    for i in range(r+1):
        z = [1]
        for j in range(r):
            z = multiply(z, g if j < i else f, cap, mod)
        for _ in range(cap):
            if not any(z):
                break
            yield z
            z = [0] + z[:-1]


def reduce_ideal(p, f, g, r, a, y_nilpotence, targets, allow_shift=False):
    """Check targets in (f,g)^r modulo p^(ar) and y^(r*y_nilpotence).

    The caller must know p^a and y^y_nilpotence belong to (f,g).
    If allow_shift, targets are delta_b, and their constant coefficients
    can change by any multiple of p^(b+1), independently per target.
    """
    cap = y_nilpotence*r
    mod = p**(a*r)
    data = list(rows(f, g, r, cap, mod))
    goals = [[(z[k] if k < len(z) else 0) % mod for k in range(cap)]
             for z in targets]
    length = 0
    active = [True] * len(goals)
    # Start at high degree. A nonunit pivot may have a nonzero annihilator
    # multiple which contributes a row to the kernel at the next step.
    for col in reversed(range(cap)):
        j = min(range(len(data)), key=lambda i: gcd(data[i][col], mod), default=None)
        val = mod if j is None else gcd(data[j][col], mod)
        z = val
        while z > 1:
            z //= p
            length += 1
        if val < mod:
            pivot = data.pop(j)
            inv = pow(pivot[col]//val, -1, mod)
            pivot = [x*inv % mod for x in pivot[:col+1]]
            assert pivot[col] == val
            for row in data:
                if row[col]:
                    assert row[col] % val == 0
                    m = row[col] // val
                    row[:col+1] = [(x-m*y) % mod for x, y in zip(row, pivot)]
            extra = [(mod//val)*x % mod for x in pivot]
            if any(extra):
                data.append(extra)
        for i, row in enumerate(goals):
            if not active[i]:
                continue
            divisor = val
            if allow_shift and col == 0:
                divisor = min(divisor, p*gcd(mod, targets[i][1]))
            if row[col] % divisor:
                active[i] = False
            elif row[col] and col:
                m = row[col] // val
                row[:col+1] = [(x-m*y) % mod for x, y in zip(row, pivot)]
    return length, active


def delta(p, b, cap):
    return [0] + [comb(p**b, j) for j in range(1, cap)]


def cubic(p, d, j, c):
    b, r = 2*d+1, d+1
    nu = (p-1)*p**(j-1)
    e = (j-1)*nu - p**(j-1) + 1
    assert e % d == 0
    s = 2*nu-e//d
    H = [sum(comb(a*p**(j-1), m) for a in range(p)) for m in range(nu+1)]
    f = multiply(H, H, 2*nu+1, p**(3*r))
    f[s] += c
    g = [0]+H
    ys = s+1
    expected = (c**d - (-1)**(b-j)) % p == 0
    assert j > 1 or (c-1) % p
    base = reduce_ideal(p, f, g, 1, 3, ys, [[p**2], [p**3]])
    assert base == (s+2, [False, True])
    tests = [delta(p, k, ys*r) for k in (b-1, b)]
    res = reduce_ideal(p, f, g, r, 3, ys, tests)
    assert res == ((s+2)*r*(r+1)//2, [False, expected]), (p, d, j, c, res)
    print("Cubic block", (p, d, j, c), "length", base[0], "last two layers", res[1])


def short_family():
    count = 0
    for p in (3, 5):
        for d in (2, 3, 4):
            r = d+1
            for a, s in ((3, 1), (5, 1), (6, 2), (7, 2), (9, 3)):
                b = d*(a-s)+2*s
                g = [0, p**s]
                tests = [delta(p, k, (a+s)*r) for k in (b-1, b)]
                for slope in (0, p):
                    f = [p**(a-s), slope, 1]
                    base = reduce_ideal(p, f, g, 1, a, a+s, [[p**(a-1)], [p**a]])
                    assert base == (a+s, [False, True])
                    res = reduce_ideal(p, f, g, r, a, a+s, tests, True)
                    assert res[0] == (a+s)*r*(r+1)//2
                    assert not res[1][0], (p, d, a, s, slope, res)
                    if slope == 0:
                        assert res[1][1]
                    count += 1
    print("Short companions, including all scalar shifts", count, "passed")


def covers():
    for d, ell, b, h0, f0, verdict in [
        (2, 487, 5, 1, 1, True),
        (3, 17497, 7, 4, 2, False),
        (3, 52489, 8, 4, 2, True),
        (4, 39367, 9, 1, 1, True),
        (5, 4960117, 11, 14, 6, False),
        (5, 6022999, 11, 17, 16, True),
        (7, 57395629, 15, 2, 2, True),
    ]:
        assert ell == 2*h0*3**b+1 and h0 % 3
        assert all(ell % j for j in range(2, isqrt(ell)+1))
        assert pow(3, f0, 2*h0) == 1
        assert all(pow(3, k, 2*h0) != 1 for k in range(1, f0))
        root = gcd(d, 3**f0-1) > 1
        js = [k+1 for k in range(1, d+1) if (3**k*(2*k-1)+1) % d == 0]
        ok = b >= 2*d+2 or (b == 2*d+1 and (root or bool(js)))
        assert verdict == ok
        print("Cover", ell, "root", root, "congruent indices", js, "verdict", ok)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    covers()
    for args in [(3, 2, 1, -1), (3, 3, 1, -1), (3, 4, 1, -1),
                 (3, 4, 2, 1), (3, 7, 3, 1), (5, 2, 1, -1)]:
        cubic(*args)
    short_family()
