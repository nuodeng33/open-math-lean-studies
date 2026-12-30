"""Independent recomputation of both powered witnesses by ordered tuples.

No import from the mask implementation. This code keeps increasing tuples,
projects the four physical rows after an independent shuffle, and removes
letter pairs by their actual positions in each tuple. Only the two scalar
inequalities use the parameters printed in the notes.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O.")

one = {(): 1}
eps = [1]*3 + [-1]*5


def lin(*terms):
    d = defaultdict(int)
    for s, a in terms:
        for i, v in a.items():
            d[i] += s*v
    return {i: v for i, v in d.items() if v}


@lru_cache(maxsize=40000)
def join(i, j):
    if set(i).intersection(j):
        return (), 0
    parity = sum(k > h for k in i for h in j)
    return tuple(sorted(i+j)), (-1)**parity


def wedge(*forms):
    out = one
    for b in forms:
        d = defaultdict(int)
        for i, x in out.items():
            for j, y in b.items():
                if len(i)+len(j) <= 16:
                    t, s = join(i, j)
                    if s:
                        d[t] += s*x*y
        out = {k: v for k, v in d.items() if v}
    return out


def xy(a, b, s=1):
    return [lin((1, i), (s, j)) for i, j in zip(a, b)]


def letters(k):
    return [{(j,): 1} for j in range(k, k+4)]


def q(a):
    xy_, xu, xv, yu, yv, uv = [wedge(i, j) for i, j in combinations(a, 2)]
    return [lin((1, x), (s, y)) for x, y, s in
            [(xy_, uv, 1), (xu, yv, -1), (xv, yu, 1),
             (xy_, uv, -1), (xu, yv, 1), (xv, yu, -1)]]


def cross(a, b):
    return lin(*[(k, wedge(a[j], b[j ^ 1])) for j, k in enumerate((1, -1, -1, 1))])


x, y, u, v = [letters(k) for k in (0, 4, 8, 12)]
p = [lin((1, a), (1, b), (s, c), (s, d)) for a, b, c, d, s in
     zip(q(x), q(u), q(y), q(v), [1, 1, 1, -1, 1, 1])]
p += [lin((1, cross(x, y)), (1, cross(u, v))),
      lin((1, cross(x, v)), (-1, cross(y, u)))]
kernel = wedge(*[lin((1, one), (s, wedge(a, y[j ^ 1])))
                 for j, (s, a) in enumerate(zip((1, -1, -1, 1), xy(x, u, 2)))])


@lru_cache(maxsize=256)
def projection(i, j):
    forms = [xy(x, u)[r] for r in i] + [u[r-4] for r in j]
    return {t[:-4]: c for t, c in wedge(kernel, *forms).items() if t[-4:] == (8, 9, 10, 11)}


def transform(L, R):
    # In concatenation order x,w,y,z the full second word y,z is even.
    # Sliding w through it costs no sign, leaving x,y,z,w.
    d = defaultdict(int)
    for i, a in L.items():
        for j, b in R.items():
            assert len(j) % 2 == 0
            p0 = projection(tuple(k for k in i if k < 4),
                            tuple(k+4 for k in j if k < 4))
            p1 = projection(tuple(k-4 for k in j if k >= 4),
                            tuple(k for k in i if k >= 4))
            for ii, c in p0.items():
                for jj, e in p1.items():
                    d[ii+tuple(r+8 for r in jj)] += a*b*c*e
    return {i: v for i, v in d.items() if v}


def odd_part(a, parity):
    return {t: c for t, c in a.items() if len(t) % 4 == parity}


def input_data():
    # Rebuild W and all 8 untransformed columns from the two endpoints.
    b, t, h = {}, {}, [{} for _ in range(6)]
    vertices = {}
    for sig in (1, -1):
        r = xy(x, y, -sig)
        z = wedge(*r)
        side = lin((1, one), (-8, wedge(*(x if sig == 1 else y))))
        e = wedge(lin((1, one), (-2, z)), side)
        vertices[sig] = e
        b = lin((1, b), (F(1, 2), e))
        t = lin((1, t), (F(sig, 2), e))
        for j, qj in enumerate(q(r)):
            h[j] = lin((1, h[j]), (F(1, 2), wedge(qj, side)))
    # E term after subtracting the mean. Write Z-e and the extra -2 e p(r)
    # in the two axes (e-Z)/sqrt(2), (e+Z)/sqrt(2).
    correction = lin(*[(-sig, wedge(wedge(*xy(x, y, -sig)),
                                     lin((1, one), (-8, wedge(*(x if sig == 1 else y))))))
                       for sig in (1, -1)])
    h += [lin((-1, t), (1, correction)), correction]
    for s, r in product((1, -1), repeat=2):
        z = transform(vertices[s], vertices[r])
        assert z[()] == 128 - 64*s*r
        assert {a: c for a, c in z.items() if len(a) == 2} == lin(
            (48*(s-r), p[7]), (-48*(s-r), p[6]))
    w = lin((F(1, 128), transform(b, b)))
    cols, j = [], {}
    for k, r in enumerate(h):
        ri = {i: (-1)**(len(i)//2 + 1)*v for i, v in r.items()}
        a = lin((F(1, 48), transform(r, b)))
        assert {t: v for t, v in a.items() if len(t) == 2} == p[k]
        assert lin((1, transform(b, ri)), (48, a)) == lin((96, odd_part(a, 2)))
        cols.append(a)
        j = lin((1, j), (F(eps[k], 128), transform(r, ri)))
    assert w[()] == 1 and j[()] == -2
    return w, cols, lin((1, j), (2, w))


def reflect(a):
    out = {}
    coefficients = (1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1)
    for t, c in a.items():
        v = ()
        for k in t:
            v, s = join(v, (k ^ 5,))
            c *= s*coefficients[k]
        out[v] = c
    return out


def partial(a, b):
    """Pair surviving output slots by physically deleting all contracted slots."""
    const = defaultdict(int)
    second = defaultdict(int)
    by_len = defaultdict(list)
    for t, v in b.items():
        by_len[len(t)].append((t, frozenset(t), v))
    for i, v in a.items():
        lhs = frozenset(i)
        for length in (len(i)-2, len(i), len(i)+2):
            for j, rhs, u in by_len[length]:
                if len(lhs ^ rhs) > 2:
                    continue
                common = lhs & rhs
                for skip in ((None, *i) if i == j else (None,)):
                    word = list(i) + [r+16 for r in j]
                    sg = 1
                    for h in common:
                        if h != skip:
                            left = word.index(h)
                            word.pop(left)
                            right = word.index(h+16)
                            word.pop(right)
                            sg *= (-1)**(left+right)
                    if not word:
                        const[len(i)] += sg*u*v
                    else:
                        assert len(word) == 2
                        second[((len(i)+length-2)//2, tuple(word))] += sg*u*v
    return lin((1, const)), lin((1, second))


def both(*terms):
    return tuple(lin(*[(s, tab[l]) for s, tab in terms]) for l in (0, 1))


def mark(a):
    return {(j-1, (k, k+16)): v*F(j, 16)
            for k in range(16) for j, v in a.items() if j}


def certify():
    w, cols, z0 = input_data()
    n = 10**6
    w1 = lin((1, w), (-1, one))

    # Pascal identity around order n-2 avoids invoking any mask power table.
    cur = prev = one
    for k in range(1, 5):
        cur = wedge(cur, w1)
        prev = lin((1, prev), (comb(n-2, k), cur))
    wprev = wedge(prev, w)
    b = wedge(wprev, w)
    odd = [odd_part(c, 2) for c in cols]
    even = [odd_part(c, 0) for c in cols]
    m = [lin((n, wedge(wprev, a))) for a in odd]

    def squares(forms):
        return lin(*[(s, wedge(a, a)) for s, a in zip(eps, forms)])

    z87 = wedge(prev, lin((F(9, 64)*comb(n, 2), squares(odd)),
                          (-F(9*n, 128), squares(even))))
    z89 = lin((n, wedge(wprev, z0)), (F(9, 16)*comb(n, 2), wedge(prev, squares(odd))))
    A, a2 = partial(b, reflect(b))
    assert a2 == mark(A)
    H = {}
    for j, c in enumerate(m):
        u0, u2 = both((1, partial(c, reflect(b))), (1, partial(b, reflect(c))))
        assert not u0
        if j == 0:
            H = {d: v for (d, w), v in u2.items() if w == (0, 1)}
        target = lin((1, p[j]), (1, {tuple(k+16 for k in t): v for t, v in reflect(p[j]).items()}))
        assert u2 == {(d, w): v*g for d, v in H.items() for w, g in target.items()}

    base = both(*[(s, partial(c, reflect(c))) for s, c in zip(eps, m)])
    for z, m2, tau, b0, cut, num in (
            (z87, F(9, 32), 3*n, 1144, 436436, 171897),
            (z89, F(9, 8), 10*n, 2160, 459067, 167348)):
        C, c2 = both((m2/2, base), (1, partial(z, reflect(b))), (1, partial(b, reflect(z))))
        assert c2 == mark(C)
        x = F(num, 10**12)
        nu = F(3, 2) + 4*b0**2

        def at(c, moment):
            return sum(v*x**(j//2)*j**moment for j, v in c.items())

        a, c, h = at(A, 0), at(C, 0), at(H, 0)
        numerator = at(C, 1)*a - c*at(A, 1)
        denominator = (tau - 1 + nu)*a - c
        assert numerator < 0 < min(a, h, denominator)
        power = nu*numerator**2/(64*x*m2*h**2*denominator**2)
        assert F(cut, n)**2 < power < F(cut+1, n)**2
        print(f"Independent tuple check PASS. All two-form coefficients and lower cut {cut}/{n}.")


if __name__ == "__main__":
    certify()
