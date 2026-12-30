"""Exact exterior algebra for SpinGain. All masks use increasing letter order.

The first partial Fourier transform orders its inputs as (x,w) and (y,z),
and its outputs as (a,eta,b,eta'). The second transform pairs two copies of
the result after changing y to R y. Arithmetic is integer or Fraction.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("Assertions are part of the certificate. Run without -O.")

ONE = {0: 1}
EPS = (1, 1, 1, -1, -1, -1, -1, -1)


def clean(a):
    return {k: v for k, v in a.items() if v}


def ax(a, s, b):
    c = a.copy()
    for k, v in b.items():
        c[k] = c.get(k, 0) + s * v
    return clean(c)


def sumof(*args):
    c = {}
    for a in args:
        c = ax(c, 1, a)
    return c


def scale(t, a):
    return {k: t*v for k, v in a.items() if t*v}


def degree(a, k):
    return {i: t for i, t in a.items() if i.bit_count() == k}


def parity(a, k):
    return {i: t for i, t in a.items() if i.bit_count() % 4 == k}


def shift(a, step):
    return {i << step: v for i, v in a.items()}


def sign(a, b):
    """Exterior sign of the concatenation a,b."""
    n = 0
    while a:
        bit = a & -a
        a -= bit
        n += (b & (bit-1)).bit_count()
    return (-1)**n


def mul(a, b):
    d = defaultdict(int)
    for i, x in a.items():
        for j, y in b.items():
            if not i & j:
                d[i | j] += sign(i, j) * x * y
    return clean(d)


def prod(*terms):
    d = ONE
    for term in terms:
        d = mul(d, term)
    return d


def letters(start):
    return tuple({1 << k: 1} for k in range(start, start+4))


def lin(x, y, c=1):
    return tuple(ax(a, c, b) for a, b in zip(x, y))


def q(x):
    ab, ac, ad, bc, bd, cd = [mul(a, b) for a, b in combinations(x, 2)]
    return [ax(ab, 1, cd), ax(ac, -1, bd), ax(ad, 1, bc),
            ax(ab, -1, cd), ax(ac, 1, bd), ax(ad, -1, bc)]


def cross(x, y):
    return sumof(*(scale(c, mul(x[i], y[i ^ 1]))
                   for i, c in enumerate((1, -1, -1, 1))))


def targets():
    a, b, c, d = [letters(i) for i in (0, 4, 8, 12)]
    p = [ax(sumof(u, v), -1 if j == 3 else 1, sumof(w, z))
         for j, (u, w, v, z) in enumerate(zip(q(a), q(b), q(c), q(d)))]
    return p + [sumof(cross(a, b), cross(c, d)), ax(cross(a, d), -1, cross(b, c))]


X, Y, U = letters(0), letters(4), letters(8)
PX, PY = prod(*X), prod(*Y)
P = targets()
OMEGA = scale(F(1, 2), sumof(*(scale(e, mul(p, p)) for e, p in zip(EPS, P))))


def kernel():
    two_form = cross(lin(X, U, 2), Y)
    exponent = ONE
    term = ONE
    for j in range(1, 5):
        term = mul(term, two_form)
        assert all(v % j == 0 for v in term.values())
        term = {k: v//j for k, v in term.items()}
        exponent = sumof(exponent, term)
    return exponent


EXP = kernel()


@lru_cache(maxsize=256)
def single(i, j):
    """T(i,j) on a pair of four-letter mask monomials."""
    a = prod(*(v for r, v in enumerate(lin(X, U)) if i >> r & 1))
    b = prod(*(v for r, v in enumerate(U) if j >> r & 1))
    return {k & 255: v for k, v in prod(a, b, EXP).items() if k & 0xf00 == 0xf00}


def fm(a, b):
    """Two interlaced copies, with the Koszul sign for swapping w and y."""
    d = {}
    for i, p in a.items():
        for j, r in b.items():
            k = (-1)**((i >> 4).bit_count() * (j & 15).bit_count())
            first = single(i & 15, j & 15)
            second = single(j >> 4, i >> 4)
            # The two words in the second integral appear in reverse order.
            k *= (-1)**((i >> 4).bit_count() * (j >> 4).bit_count())
            d = ax(d, p*r*k, mul(first, shift(second, 8)))
    return d


def endpoint(s):
    x = prod(*lin(X, Y, -s))
    c = ax(ONE, -8, PX if s == 1 else PY)
    return mul(ax(ONE, -2, x), c), mul(x, c)


def dual_column(m):
    """Each M_i already carries an additional surface two-form."""
    return {k: v * (-1)**(k.bit_count()//2 + 1) for k, v in m.items()}


WIN = scale(F(1, 2), sumof(endpoint(1)[0], endpoint(-1)[0]))
VIN = [sumof(mul(a, ax(ONE, -4, PY)), mul(b, ax(ONE, -4, PX)))
       for a, b in zip(q(X), q(Y))]
VIN += [scale(4, ax(PX, -1, PY)), ax(prod(*lin(X, Y)), -1, prod(*lin(X, Y, -1)))]
W = scale(F(1, 128), fm(WIN, WIN))
M = [scale(F(1, 48), fm(v, WIN)) for v in VIN]
assert W[0] == 1 and W == parity(W, 0) and degree(W, 4) == scale(F(-1, 4), OMEGA)
assert [degree(m, 2) for m in M] == P


def reflection(a):
    """R on the 16 letters of one block."""
    result = {}
    for mask, value in a.items():
        dest = 0
        n = 0
        while mask:
            bit = mask & -mask
            mask -= bit
            i = bit.bit_length() - 1
            j = i ^ 5
            n += i.bit_count() + (dest >> j).bit_count()
            dest |= 1 << j
        result[dest] = (-1)**n * value
    return result


assert reflection(W) == W
for p, s in zip(P, EPS):
    assert reflection(p) == scale(s, p)


def lower(p, a):
    """Adjoint of multiplication by p."""
    d = defaultdict(int)
    for mask, x in a.items():
        for part, y in p.items():
            if part & mask == part:
                d[mask ^ part] += sign(part, mask ^ part) * x * y
    return clean(d)


def inner(a, b):
    """The constant term of the second transform, as a polynomial in t."""
    d = defaultdict(int)
    for mask, x in a.items():
        n = mask.bit_count()
        d[n] += x*b.get(mask, 0)*(-1)**(n//2)
    return clean(d)


D = {(1 << i) | (1 << (i+16)): 1 for i in range(16)}
DIFF = [0] + [(1 << i) | (1 << j) for i, j in combinations(range(16), 2)]


def low(a, b):
    """All two-form coefficients of the crossed contraction as polynomials in t."""
    out = defaultdict(lambda: defaultdict(int))
    for i, p in a.items():
        for diff in DIFF:
            j = i ^ diff
            r = b.get(j, 0)
            if not r:
                continue
            unpaired = (0,) if diff else (1 << h for h in range(16) if i >> h & 1)
            for u in unpaired:
                k = (i & j) ^ u
                n = k.bit_count()
                left, right = i ^ k, j ^ k
                sg = sign(k, diff) * (-1)**(n*(n-1)//2 + n*left.bit_count())
                out[n][left | (right << 16)] += sg * p * r
    return {j: clean(r) for j, r in out.items() if clean(r)}


def merge(*args):
    out = defaultdict(dict)
    for c, tab in args:
        for j, row in tab.items():
            out[j] = ax(out[j], c, row)
    return {j: row for j, row in out.items() if row}


def coeff(tab, target):
    """Require exact equality on every mask, including those outside target."""
    result = {}
    i = next(iter(target))
    for j, row in tab.items():
        r = F(row.get(i, 0), target[i])
        assert scale(r, target) == row, (j, len(row), len(target))
        result[j] = r
    return result


def prime16(p):
    return {j-1: F(j, 16)*v for j, v in p.items() if j and v}


@lru_cache(maxsize=12)
def wpow(n):
    """W has no nonconstant term below degree four. The fifth power vanishes."""
    assert n >= 0
    rem = ax(W, -1, ONE)
    out = state = ONE
    for j in range(1, 5):
        state = mul(state, rem)
        out = ax(out, comb(n, j), state)
    return out
