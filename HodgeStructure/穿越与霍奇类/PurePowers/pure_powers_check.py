"""Exact arithmetic tests for pure-powers-I, II, III. None certifies geometry."""
from fractions import Fraction as F
from math import comb, factorial


def solve(a, b):
    d = len(a)
    u = [[F(t) for t in row] + [F(y)] for row, y in zip(a, b)]
    for j in range(d):
        k = next(k for k in range(j, d) if u[k][j])
        u[k], u[j] = u[j], u[k]
        u[j] = [x / u[j][j] for x in u[j]]
        for k in range(d):
            if k != j:
                u[k] = [x - u[k][j] * y for x, y in zip(u[k], u[j])]
    return [row[-1] for row in u]


def product_of_forms(forms, h):
    zero = (0,) * len(h)
    z = {zero: F(1)}
    for form in forms:
        out = {}
        for j, a in enumerate(form):
            if a:
                for m, b in z.items():
                    if j and m[j - 1] >= h[j - 1]:
                        continue
                    w = list(m)
                    if j:
                        w[j - 1] += 1
                    w = tuple(w)
                    out[w] = out.get(w, 0) + a * b
        z = out
    return z


def eval_poly(poly, x):
    a = F(0)
    for t in poly[::-1]:
        a = a * x + t
    return a


def smallest_root_near(poly):
    # For our small test sizes the initial exact bracket is enough.
    step = F(1, 100)
    l = F(0)
    a = eval_poly(poly, l)
    assert a > 0
    while True:
        b = eval_poly(poly, l + step)
        if b <= 0:
            break
        l += step
        assert l < 20
    r = l + step
    for _ in range(50):
        m = (l + r) / 2
        if eval_poly(poly, m) > 0:
            l = m
        else:
            r = m
    return l


def batch(h, degrees):
    r = len(h)
    ell = [[F(int(j == i)) + F(int(j == r - 1 and i < r - 1), 50)
            + F(1, 5000) for j in range(r)] for i in range(r)]
    h0 = list(h)
    h0[-1] -= 1
    val = product_of_forms([[1] + c for i, c in enumerate(ell)
                            for _ in range(h0[i])], h)
    bc = [F(1)] + [F(1, 100) for _ in range(r - 1)] + [F(1)]
    rows, xs = [], []
    for i, p in enumerate(degrees):
        def co(a, j):
            k = list(h)
            k[i] -= a
            if j:
                k[j - 1] -= 1
            return val.get(tuple(k), 0) * comb(p, a) * (-1)**(p - a)

        ps = [[co(a, j) for a in reversed(range(p + 1))]
              for j in range(r + 1)]
        row = [sum(x * y for x, y in zip(bc, col)) for col in zip(*ps)]
        x = smallest_root_near(row)
        xs.append(x)
        rows.append([eval_poly(g, x) for g in ps])
    b = solve([t[:-1] for t in rows], [-t[-1] for t in rows]) + [F(1)]
    assert min(b) > 0
    for row in rows:
        assert sum(x * y for x, y in zip(row, b)) == 0
    for p in range(1, max(degrees) + 1):
        cols = []
        for j in range(r):
            f = product_of_forms([[0] + b[1:]] +
                [[0] + c for i, c in enumerate(ell)
                 for _ in range(h0[i] - p * int(i == j))], h)
            cols.append([f.get(tuple(t - p * int(i == s)
                for s, t in enumerate(h)), 0) for i in range(r)])
        solve(cols, [1] * r)  # full rank required
    for i, p in enumerate(degrees):
        expansion = product_of_forms([b] +
          [[1] + c for j, c in enumerate(ell) for _ in range(h0[j])] +
          [[-xs[i]] + [int(i == j) for j in range(r)]] * p, h)
        assert expansion.get(tuple(h), 0) == 0
    print("passed", h, degrees)


def finite_differences():
    for p in range(1, 13):
        for z in [F(-193, 7), F(0), F(211, 43)]:
            M = 50
            t = z / factorial(p)
            u = sum((-1)**(p-1-j) * comb(p-1, j)
              * ((M + t + j)**p - (M + j)**p) for j in range(p))
            assert u == z


if __name__ == "__main__":
    assert __debug__
    for h, degrees in [
        ([4], [3]), ([3, 3], [1, 2]), ([4, 4], [3, 3]),
        ([5, 6, 5], [1, 2, 4]), ([4, 5, 4], [2, 3, 3])]:
        batch(h, degrees)
    finite_differences()
    print("all exact determinant, positivity, cancellation and finite difference checks passed")