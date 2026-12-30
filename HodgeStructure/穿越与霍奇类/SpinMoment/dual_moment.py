"""Integer determinant sample for the two different moment representations.

Angles in a single row can be replaced by 0, pi/4, pi/2, 3pi/4 for the
unmarked rank and all overdetermined moments. For S_i S_j the seventh
column itself is the difference of the first two coordinate volumes.
"""
from fractions import Fraction as F
from itertools import permutations, product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions.")


@lru_cache(maxsize=None)
def det(row):
    if len(row) == 1:
        return row[0][0]
    return sum((-1)**j * v * det(tuple(r[:j] + r[j+1:] for r in row[1:]))
               for j, v in enumerate(row[0]) if v)


def block(a, b):
    return ((a[0], -a[1], b[0], -b[1]), (a[1], a[0], b[1], b[0]))


slots = (block((1, 0), (0, 0)), block((0, 0), (1, 0)),
         block((15, 12), (20, -9)), block((-20, 9), (15, 12)))
# cosh t=5/4, sinh t=3/4, cos theta=3/5, sin theta=4/5.
scale = (1, 1, 20, 20)
degrees = (0, 1, 1, 1, 1, 2)


def choices(i):
    a, b = slots[i]
    return ((), (a,), (b,), (tuple(x+y for x, y in zip(a, b)),),
            (tuple(x-y for x, y in zip(a, b)),), (a, b))



import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "SpinGain"))

from sg_exterior import VIN, WIN, lower, mul, prod, q, scale as scaled, shift, sign, sumof


def norm(a):
    return {k: F(v, 2**(k.bit_count()//2)) for k, v in a.items()}


def projection_check(scalar, linear, rank, w, mu):
    h = [*slots[2], *slots[3]]
    forms = [{1 << (4*k+j): v for k, v in enumerate(row) if v} for row in h for j in range(4)]

    @lru_cache(maxsize=10000)
    def transform(mask):
        if not mask:
            return {0: 1}
        z = mask & -mask
        return mul(forms[z.bit_length()-1], transform(mask-z))

    def rotate(a):
        return sumof(*(scaled(F(v, 20**k.bit_count()), transform(k)) for k, v in a.items()))

    def top(a, b):
        return sum(v*b.get(65535-k, 0)*sign(k, 65535-k) for k, v in a.items())

    v, col = norm(WIN), norm(VIN[0])
    L = mul(v, shift(v, 8))
    first, second = mul(col, shift(v, 8)), mul(v, shift(col, 8))
    R = rotate(L)
    LR = sumof(scaled(mu[0], first), scaled(mu[1], second))
    RR = rotate(sumof(scaled(mu[2], first), scaled(mu[3], second)))
    line = [{1 << (4*k+j): v for k, v in enumerate(w)} for j in range(4)]
    p, omega = prod(*line), q(line)[0]
    assert top(L, R) == rank
    assert scalar == -F(8, 3)*top(lower(p, L), R)
    assert linear == F(8, 3)*(top(lower(omega, LR), R) + top(lower(omega, L), RR))
    print("94 PASS. Independent scalar and mixed projections", scalar/rank, linear/rank)


def verify():
    rank = F(0)
    scalar = linear = F(0)
    w, mu = (1, 2, -1, 3), (2, 1, -1, 3)
    gram = [[0]*4 for _ in range(4)]
    moments = [[0]*4 for _ in range(4)]
    diagonal = [0]*4
    for k in product(range(6), repeat=4):
        d = [degrees[j] for j in k]
        if sum(d) not in (4, 5):
            continue
        rows, labels = [], []
        weight = F(1)
        for s in range(4):
            for r in choices(s)[k[s]]:
                z = scale[s]**2 * (2 if k[s] in (3, 4) else 1)
                weight /= z*z
                rows.append(r)
                labels.append((s, z))
        if sum(d) == 4:
            term = weight*det(tuple(rows))**4
            rank += term
            score = [(2 if i >= 2 else -2)*(int(v == 1)-int(v == 2))
                     for i, v in enumerate(k)]
            for i, j in permutations(range(4), 2):
                gram[i][j] += term*score[i]*score[j]
        else:
            e = [0]*4
            left = [0]*4
            for p, (s, z) in enumerate(labels):
                b = (-1)**p*det(tuple(rows[:p]+rows[p+1:]))
                e[s] += z*b**2
                if s < 2:
                    for l in range(4):
                        left[l] += b*rows[p][l]
            a = [F(d[i]*e[i], 4) for i in range(4)]
            ell = sum(a0*b0 for a0, b0 in zip(left, w))**2
            ell += sum(a0*b0 for a0, b0 in zip(left, (-w[1], w[0], -w[3], w[2])))**2
            scalar += weight*ell**2
            linear += F(8, 3)*weight*ell*sum(c*d for c, d in zip(mu, a))
            for i in range(4):
                diagonal[i] += weight*e[i]**2
                for j in range(4):
                    moments[i][j] += weight*a[i]*a[j]
    assert rank > 0
    assert diagonal == [rank]*4
    for i in range(4):
        assert moments[i][i] == F(5, 32)*rank
        for j in range(4):
            if i != j:
                assert gram[i][j] == 8*moments[i][j] >= 0
    x = F(17, 8)
    y = F(-7, 25)
    R = 8 + 24*(x*x+y*y) + 4*(x**4+y**4)
    vals = [(x+y)*(16+9*x*x+9*y*y-2*x*y), (x-y)*(16+9*x*x+9*y*y+2*x*y),
            2*(x*x-y*y)*(2*x*x+2*y*y+5)]
    assert R == rank
    assert vals == [gram[0][2], gram[0][3], gram[0][1]]
    print("PASS. Overdetermined squared minors reproduce all six off-diagonal signs.")
    projection_check(scalar, linear, rank, w, mu)
    print("Rank", rank, "normalised correlations", [v/R for v in vals])


if __name__ == "__main__":
    verify()
