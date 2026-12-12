"""Exact finite checks for the correct-only row estimate."""
from fractions import Fraction as F
from itertools import product
from random import Random


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def norm2(x):
    return dot(x, x)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def scale(k, x):
    return tuple(k*a for a in x)


def data(L):
    return [(1, p, c) for p in range(L+1) for c in range(1, L+1) if p != c]


def label(x):
    return 1 if x[2] > x[1] else -1


def geometry():
    total = 0
    for L in (4, 5, 6):
        points = data(L)
        for s in (-1, 1):
            right = [x for x in points if label(x) == s]
            wrong = [x for x in points if label(x) != s]
            for k, x, z in product(wrong, right, right):
                a, b = x[1]-k[1], x[2]-k[2]
                p, q = z[1]-k[1], z[2]-k[2]
                if p*b != q*a:
                    continue
                t = F(p, a) if a else F(q, b)
                assert t > 0 and add(k, scale(t, (0, a, b))) == z
                assert t <= L
                total += 1
    return total


def segments():
    rng = Random(5714)
    grid = data(5)
    eta = F(1, 512)
    # First examples have x=(2,1) or x=(0,1) exactly on the boundary.
    # Uniform and varying residuals need not come from a logistic trajectory.
    examples = [(1, (2, -1, 0)), (1, (1, -1, 1)), (-1, (1, 1, -1)),
                (1, (5, -1, -3)), (-1, (2, 1, -2))]
    checks = openings = both = 0
    for s, base in examples:
        assert all(dot(x, base) <= 0 for x in grid if label(x) != s)
        for trial in range(4):
            u0 = scale(F(50), base)
            u, A = u0, F(1)
            V = squares = T = E = Fneg = F(0)
            crossed = False
            for _ in range(14):
                signed = [dot(x, u) for x in grid]
                idx = [i for i, z in enumerate(signed) if z > 0]
                assert idx
                wrong = [i for i in idx if label(grid[i]) != s]
                if wrong and not crossed:
                    openings += 1
                    crossed = True
                if wrong and len(wrong) != len(idx):
                    both += 1
                raw = [1 if not trial else rng.randrange(1, 31) for _ in grid]
                denominator = sum(raw)
                dA, du = F(0), (F(0),)*3
                for i in idx:
                    x = grid[i]
                    y = s*label(x)
                    r = eta*F(raw[i], denominator)
                    dA += r*y*signed[i]
                    du = add(du, scale(r*A*y, x))
                    v = r*A
                    V += v
                    old = y*dot(x, u0)
                    if old >= 0:
                        E += v*old
                    else:
                        Fneg -= v*old
                u = add(u, du)
                A += dA
                squares += norm2(du)
                T += dA*dA
                diff = add(u, scale(-1, u0))
                assert A*A == 1+2*(E-Fneg)+norm2(diff)+T-squares
                assert V*V <= 2*norm2(diff) <= 2*121*V*V
                assert A > 0 and A*A >= F(1, 2)+V*V/4+E+T/2
                checks += 1
    assert openings and both
    return checks, openings, both


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("collinear cases", geometry())
    print("prefixes, opening segments, mixed steps", segments())
