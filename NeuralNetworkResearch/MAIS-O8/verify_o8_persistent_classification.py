"""Exact finite checks for PERSISTENT-CLASSIFICATION.md. Python 3.10+.

Run with python -B verify_o8_persistent_classification.py. The proof of
the search bounds and the polynomial degree bounds is in the note.
"""

from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("This verifier requires assertions enabled.")


def dot(x, y):
    return sum(u * v for u, v in zip(x, y, strict=True))


def ramp_sum(a, d):
    """Sum of [a-d*c]_+ over integers c >= 1."""
    m = max(0, a // d)
    return m * a - d * m * (m + 1) // 2


def balance(b, r, d, length):
    """Unweighted signed ReLU sum over the actual length-L grid."""
    n = b // (r + d)
    assert n <= length
    ssum = (2*n**3 + 9*n*n + 10*n + 3*(n % 2)) // 24
    value = n*b - r*n*(n+1)//2 - d*ssum
    for s in range(n + 1, (b - 1) // r + 1):
        a = b - r*s
        value -= ramp_sum(a - d*max(0, s-length-1), d)
        z = a - d*(s//2)
        value += 2*ramp_sum(z, d) + (max(0, z) if s % 2 == 0 else 0)
    return value


def ties(r, d, b, length):
    t = r + d
    return [(1, (b-t*c)//r, c) for c in range(1, b//t + 1)
            if (b-t*c) % r == 0 and (b-t*c)//r <= length and b != (r+t)*c]


def gradient(r, d, b, length):
    """Sum of y*x for strict active points, using row sums over p."""
    g = [0, 0, 0]
    for c in range(1, b//(r+d) + 1):
        p = min(length, (b - (r+d)*c - 1) // r)
        pos, neg = min(p+1, c), max(0, p-c)
        g[0] += pos - neg
        g[1] += pos*(pos-1)//2 - neg*(p+c+1)//2
        g[2] += (pos-neg)*c
    return g


def direct_check():
    """Replay the shell and row formulas independently on small grids."""
    count = 0
    for length in range(4, 13):
        xs = [(1, p, c) for c in range(1, length+1)
              for p in range(length+1) if p != c]
        for t in range(2, length+1):
            for r in range(1, t):
                for b in range(t+1, t*length+1):
                    d = t-r
                    u = (b, -r, -t)
                    g = [0, 0, 0]
                    tied = []
                    for x in xs:
                        z = dot(x, u)
                        if z == 0:
                            tied.append(x)
                        if z > 0:
                            for i in range(3):
                                g[i] += x[i] if x[2] > x[1] else -x[i]
                    assert g == gradient(r, d, b, length)
                    assert dot(u, g) == balance(b, r, d, length)
                    assert tied == ties(r, d, b, length)
                    count += 1
    print("Independent grid checks", count)


def bounds(b, r, d):
    t = r+d
    low = max(4, t, (b+t-1)//t)
    return low, max(low, (b-t)//r)


def record(out, r, d, b, length):
    low, cap = bounds(b, r, d)
    if (low <= length <= cap and balance(b, r, d, length) == 0
            and len(ties(r, d, b, length)) >= 2):
        out.add((d, r, b, length, length == cap))


def small_parameters():
    results = set()
    for r in range(1, 400):
        upper_t = max(82, 2*r) if r < 60 else r+6
        for t in range(r+1, upper_t+1):
            d = t-r
            if gcd(r, d) != 1:
                continue
            lo = r+1
            hi = (12*r+17*d-1)//(2*d)
            if r >= 60:
                lo = max(lo, (6*r-27*d+d-1)//d)
            if lo > hi:
                continue
            if r >= 60*d:
                # Strictly decreasing balance in b on the search interval.
                end = t*(hi+1)-1
                for length in range(max(4, t, lo), bounds(end, r, d)[1]+1):
                    a, c = t*lo, min(t*length, end)
                    while a < c:
                        b = (a+c)//2
                        if balance(b, r, d, length) > 0:
                            a = b+1
                        else:
                            c = b
                    record(results, r, d, a, length)
            else:
                for n in range(lo, hi+1):
                    if 3*(t-2)*(t-1) > t*(n+1)*(n+2):
                        continue
                    for b in range(t*n, t*(n+1)):
                        # At fixed b the balance is nonincreasing in length.
                        low, cap = bounds(b, r, d)
                        if balance(b, r, d, cap) > 0 or balance(b, r, d, low) < 0:
                            continue
                        for length in range(low, cap+1):
                            record(results, r, d, b, length)
    return results


def family(r, d):
    assert 1 <= d <= 3 and gcd(r, d) == 1
    return (d, r, 6*r*r//d + 5*r + min(d, 2),
            6*r//d + (3 if d == 3 else 2), d == 3)


def large_parameters():
    isolated = set()
    identities = set()
    count = 0
    for d in range(1, 7):
        step = 2*d*d
        for r in range(400, 400+step):
            if gcd(r, d) != 1:
                continue
            for j, k in product(range(1, 8), range(41)):
                count += 1
                vals = []
                # The note proves degree at most three for every progression.
                for z in range(4):
                    R = r + step*z
                    b = 6*R*R//d + 5*R + k
                    length = 6*R//d - 1 + j
                    assert b//(R+d) == 6*R//d - 1
                    vals.append(balance(b, R, d, length))
                a, b1, b2, b3 = vals
                slope = b1-a
                assert slope == b2-b1 == b3-b2
                if k == 0:
                    assert a > 0 and slope >= 0
                if k == 40:
                    assert a < 0 and slope <= 0
                if a == slope == 0:
                    identities.add((d, r, j, k))
                elif slope and a % slope == 0 and a*slope <= 0:
                    R = r - step*(a//slope)
                    b = 6*R*R//d + 5*R + k
                    length = 6*R//d - 1 + j
                    assert balance(b, R, d, length) == 0
                    if len(ties(R, d, b, length)) >= 2:
                        assert j < 7 and length < bounds(b, R, d)[1]
                        record(isolated, R, d, b, length)
    # Check every residue modulo 2*d*d, not just the projected residue.
    expected = {(1, 0, 3, 1), (2, 1, 3, 2)}
    expected |= {(d, u, 3, d) for d in (3, 6) for u in (1, d-1)}
    expected |= {(3, u, j, 2) for u in (1, 2) for j in range(4, 8)}
    expected |= {(6, 5, j, 4) for j in range(4, 8)}
    full = {(d, r, j, k) for d, u, j, k in expected
            for r in range(400, 400+2*d*d) if r % d == u}
    assert identities == full
    assert count == 28126 and len(full) == 138 and len(isolated) == 5
    print("Progressions, identities, isolated rays", count, len(full), len(isolated))
    return isolated


SPORADIC = {
    (1, 2, 37, 13, False),
    (2, 5, 105, 16, False),
    (3, 1, 16, 4, False),
    (3, 5, 87, 11, False),
    (3, 5, 88, 11, False),
    (3, 7, 141, 15, False),
    (3, 10, 257, 21, False),
    (3, 26, 1497, 52, False),
    (4, 9, 169, 17, True),
    (4, 11, 239, 20, True),
    (4, 15, 429, 23, False),
    (4, 31, 1610, 47, False),
    (4, 179, 48980, 268, False),
    (4, 1169, 2055709, 1753, False),
    (4, 1171, 2062739, 1756, False),
    (5, 314, 119894, 378, False),
    (5, 416, 209759, 500, False),
    (5, 589, 419284, 706, False),
    (5, 1709, 3513380, 2051, False),
}


def masks(r, d, b, length):
    ts = ties(r, d, b, length)
    g = gradient(r, d, b, length)
    hs = []
    for flags in product((0, 1), repeat=len(ts)):
        h = g.copy()
        for f, x in zip(flags, ts, strict=True):
            if f:
                for j in range(3):
                    h[j] += x[j] if x[2] > x[1] else -x[j]
        hs.append(tuple(h))
    return g, ts, hs


def finite_angles(rows):
    bad = {}
    top = set()
    for d, r, b, length, last in rows:
        g, ts, hs = masks(r, d, b, length)
        assert 2 <= len(ts) <= 4 and {p < c for _, p, c in ts} == {False, True}
        assert all(dot(a, h) > 0 for a, h in product(hs, hs))
        for x in ts:
            _, p, c = x
            if c == length:
                assert not last
                top.add((d, r, b, length))
                assert all(dot(x, h) > 0 for h in hs)
            vals = [dot(x, h) for h in hs]
            if p > c:
                assert max(vals) < 0
            elif min(vals) <= 0:
                # If every other gate of positive label is on and
                # every gate of negative label is off.
                off = dot(x, g) + sum(dot(x, y) for y in ts
                                      if y[2] > y[1] and y != x)
                bad[(d, r, b, length, p, c)] = (min(vals), max(vals),
                                                 off, off + dot(x, x))
    assert top == {(3, 1, 16, 4), (3, 5, 88, 11)}
    assert bad == {
        (1, 1, 12, 8, 2, 5): (-88, 28, -2, 28),
        (1, 2, 35, 14, 4, 9): (-98, 270, 172, 270),
        (1, 2, 37, 13, 5, 9): (-128, 294, 187, 294),
        (2, 1, 10, 5, 1, 3): (-22, 0, -11, 0),
        (2, 3, 44, 11, 3, 7): (-115, -3, -62, -3),
        (2, 5, 105, 16, 7, 10): (-679, -229, -379, -229),
        (3, 1, 9, 5, 1, 2): (-18, -4, -10, -4),
        (3, 4, 54, 11, 3, 6): (-179, -90, -136, -90),
        (3, 7, 135, 17, 5, 10): (-148, 84, -42, 84),
    }
    print("Finite angle rows, top ties, positive exceptions", len(rows), len(top), len(bad))


def tail_angles():
    for d, start in ((1, 400), (2, 401), (3, 400), (3, 401)):
        values = []
        for index in range(7):
            r = start+d*index
            _, _, b, length, _ = family(r, d)
            g, ts, hs = masks(r, d, b, length)
            assert len(ts) == (4 if d == 1 else 2)
            slopes = [dot(x, h)*(1 if x[2] > x[1] else -1)
                      for x, h in product(ts, hs)]
            products = [dot(a, h) for a, h in product(hs, hs)]
            values.append(slopes + products)
        # Newton coefficients of all degree-at-most-six inequalities.
        for vals in zip(*values, strict=True):
            for i in range(7):
                assert vals[0] >= 0 and (i > 0 or vals[0] > 0)
                vals = [v-u for u, v in zip(vals, vals[1:])]
    print("All four infinite angle progressions passed")


def main():
    direct_check()
    small = small_parameters()
    families = {family(r, d) for r in range(1, 400)
                for d in (1, 2, 3) if gcd(r, d) == 1}
    assert families <= small and len(families) == 865 and len(small) == 879
    print("Small rows, family rows, other rows", len(small), len(families),
          len(small-families))
    large = large_parameters()
    assert (small - families) | large == SPORADIC
    print("Full exceptional list matched", len(SPORADIC))
    finite_angles(families | SPORADIC)
    tail_angles()


if __name__ == "__main__":
    main()
