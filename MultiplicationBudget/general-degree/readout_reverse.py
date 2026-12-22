"""Independent readout ranks. Interpolate in X and differentiate by reverse accumulation."""

from itertools import combinations_with_replacement

from flint import nmod_mat as Mat
from flint import nmod_poly as Poly

if not __debug__:
    raise RuntimeError("enable assertions")


def inverse_series(chart, n, p, count):
    t = Poly([0, 1], p)
    zero = t**0 * 0
    one = t**0
    tape = []

    class Entry:
        def __init__(self, v, *pairs):
            self.v = v.truncate(count)
            self.back = pairs
            self.dv = zero
            tape.append(self)

        def __add__(self, a):
            if isinstance(a, Entry):
                return Entry(self.v + a.v, (self, 1), (a, 1))
            return Entry(self.v + a, (self, 1))

        __radd__ = __add__

        def __sub__(self, a):
            return self + a * (-1)

        def __mul__(self, a):
            if isinstance(a, Entry):
                return Entry(self.v * a.v, (self, a.v), (a, self.v))
            return Entry(self.v * a, (self, a))

        __rmul__ = __mul__

    def output(w, x):
        x2 = x * x % p
        x4 = x2 * x2 % p

        def add(j, l):
            return sum(w[j + i] * v for i, v in enumerate(l))

        l = w[0] * x2 + w[1] * x + x4
        h = add(2, [pow(x, j, p) for j in (6, 5, 4, 3, 2, 1)]) + pow(x, 8, p)
        m = h * l
        e = [h, x4, x2, x]
        u = [m] + e + [1]
        f = m + add(8, e)
        if chart == "A":
            a = f * (w[12] * x2 + w[13] * x + x4)
            return (a + add(14, u)) * (a + add(20, u[:-1])) + add(25, u)
        r = h + add(12, e[1:])
        if chart == "B":
            return (f * r + add(15, u[:-1])) * (m + add(20, e + [1])) + add(25, u)
        b = add(15, e)
        if chart == "C":
            return ((f + b) * (f - b) + add(20, u[:-1])) * (r + w[19]) + add(25, u)
        k = add(19, e)
        top = (f + b) * (f - b) + w[23] * (r - k) * (r + k)
        cross = ((f + b) * (r - k) + (f - b) * (r + k)) * pow(2, -1, p)
        if chart == "7":
            return (top + w[24] * cross + add(25, u)) * (cross + add(31, u)) + add(
                37, u
            )
        assert chart == "39"
        v = [x, x2, x4, h, m, cross, top]
        z = (top + add(24, v[:6])) * (cross + add(30, v[:5]))
        return (z + add(35, v)) * (m + add(42, v[:4])) + add(46, v + [z, 1])

    def reverse(z, x):
        tape.clear()
        w = [Entry(a) for a in z]
        f = output(w, x)
        f.dv = one
        for a in reversed(tape):
            for b, c in a.back:
                b.dv = (b.dv + a.dv * c).truncate(count)
        return [a.dv for a in w]

    seed = 1
    base = []
    for i in range(n):
        seed = seed * 48271 % 2147483647
        base.append((seed % p) * one)
    low = (8, 6, 5, 3)
    high = [j for j in range(n) if j not in (0, 1, 2, 4, *low)]
    V = Mat([[pow(x, j, p) for j in range(n)] for x in range(n)], p)
    value = [output(base, x) for x in range(n)]
    c = V.solve(Mat([[int(v[0]) - pow(x, n + 1, p)] for x, v in enumerate(value)], p))
    guess = base[:]
    delta = [t**i for i in (1, 3, 7, 12)]
    y = [delta[i] + int(c[j, 0]) for i, j in enumerate(low)]
    target = [
        val + sum(m * pow(x, j, p) for m, j in zip(delta, low, strict=True))
        for x, val in enumerate(value)
    ]
    L = Mat([[int(a[0]) for a in reverse(base, x)] for x in range(n)], p).inv()
    for j in range(1, count):
        v = Mat([[int((target[x] - output(guess, x))[j])] for x in range(n)], p)
        step = L * v
        guess = [a + t**j * int(step[i, 0]) for i, a in enumerate(guess)]
    assert all(not (output(guess, x) - target[x]).truncate(count) for x in range(n))
    B = [reverse(guess, x) for x in range(n)]
    J = [Mat([[int(q[i]) for q in row] for row in B], p) for i in range(count)]
    M = [L * V]
    for j in range(1, count):
        w = J[1] * M[j - 1]
        for e in range(2, j + 1):
            w += J[e] * M[j - e]
        M.append(-L * w)
    d = [one, guess[2], guess[3], guess[5]]

    def D(i, j):
        return Poly([int(a[(2, 3, 5)[i], j]) for a in M], p)

    return y, d, D, guess, high


def replay(chart, n, p, count):
    y, d, D, _, high = inverse_series(chart, n, p, count)
    low = (8, 6, 5, 3)
    rows = []
    for i in range(3):
        cols = []
        for j in range(4):
            a = D(i, low[j])
            b = d[i + 1] if j == 0 else int(j != i + 1) - 1
            cols.append(a)
            for u in range(4):
                cols.append(a * y[u] + d[u] * b)
            for u, v in combinations_with_replacement(range(4), 2):
                cols.append(a * y[u] * y[v] + (d[u] * y[v] + d[v] * y[u]) * b)
        cols.extend(D(i, j) for j in high[:-1])
        rows.append(cols)
    m = len(high) + 59
    mm = Mat([[int(v[j // 3]) for v in rows[j % 3]] for j in range(m)], p)
    return int(mm.det())


if __name__ == "__main__":
    cases = (
        ("A", 31, 30, 2815),
        ("B", 31, 232, 61526),
        ("C", 31, 234, 25846),
        ("7", 43, 649, 41639),
        ("39", 55, 821, 25835),
    )
    for chart, n, a, b in cases:
        x, y = replay(chart, n, 1009, 36), replay(chart, n, 65537, 36)
        assert (x, y) == (a, b)
        print(chart, "reverse determinants modulo 1009 and 65537:", x, y)
