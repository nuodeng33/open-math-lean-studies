"""Finite identities and inequalities for BOUNDED-READOUT-CONVERGENCE."""
from fractions import Fraction as F
from itertools import product
from random import Random


def primitive(x):
    return x*abs(x)/2


def signed_primitive():
    checks = 0
    for x, g, t in product(range(-8, 9), range(-30, 31), (2, 4, 8, 24)):
        w, eta = F(x, 4), F(1, t)
        d = eta*g
        assert abs(primitive(w+d)-primitive(w)-abs(w)*d) <= d*d/2
        assert abs(w*g) == abs(w)*g+2*abs(w)*max(-g, 0)
        checks += 1
    return checks


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def radial():
    # Artificial nonnegative rational residuals. Keep both signs of the
    # small row, with and without the large-gradient escape alternative.
    rng = Random(7102)
    gamma, delta, nu = F(1, 2), F(1, 128), F(1, 16)
    checked = deep_count = escape_count = 0
    for s, sign, escape in product((-1, 1), (-1, 1), (False, True)):
        for _ in range(300):
            a = sign*F(rng.randrange(1, 16), 8)
            y = [-1, -1, -1, 1, 1, 1]
            beta = [F(rng.randrange(1, 17), 128) for _ in y]
            heights = [F(rng.choice((0, 1, 2, 128, 512, 8192)), 1024) for _ in y]
            g = s*dot(beta, [z*l for z, l in zip(heights, y, strict=True)])
            q = g*g+(64 if escape else 0)**2
            D = a*a*sum(b for z, b in zip(heights, beta, strict=True) if z > 0)
            Dc = a*a*sum(b for z, b in zip(heights, beta, strict=True)
                         if z >= gamma*abs(a))
            deep = not escape and any(z >= delta*abs(a) and l == -s
                                      for z, l in zip(heights, y, strict=True))
            paid = a*a if deep else 0
            assert abs(a)*max(0, -g) <= delta*D+nu*q+paid/(4*nu)
            assert Dc <= paid+nu*q+(abs(a*g)+delta*D)/gamma
            deep_count += deep
            escape_count += escape
            checked += 1
    return checked, deep_count, escape_count


def projection():
    rng = Random(8012)
    checked = 0
    for _ in range(75):
        # A fixed plane spanned by (1,0,1) and (1,1,2).
        normal = (1, 1, -1)
        def proj(v):
            return [x-F(dot(v, normal), 3)*r for x, r in zip(v, normal, strict=True)]
        u = [F(rng.randrange(-10, 11)) for _ in range(3)]
        P0 = proj(u)
        small, other, squares = F(0), F(0), F(0)
        for _ in range(24):
            x, y = F(rng.randrange(-10, 11), 7), F(rng.randrange(-10, 11), 9)
            v = [x, y, x+y]
            e = [F(rng.randrange(-10, 11), 11) for _ in range(3)]
            step = [a+b for a, b in zip(v, e, strict=True)]
            p = proj(step)
            small += dot(u, v)
            other += dot(proj(u), e)
            squares += dot(p, p)
            u = [a+b for a, b in zip(u, step, strict=True)]
            assert 2*small == dot(proj(u), proj(u))-dot(P0, P0)-2*other-squares
            checked += 1
    return checked


def cuts():
    checked = 0
    for C, H in product(range(1, 8), range(1, 4)):
        L = 4*(C+2)*H*H+1
        for i, j in product(range(16), repeat=2):
            Q = F(L*i, 16)
            D = F(L*(15-i), 16)
            Qb = F(L, 16)+F(j+1, 20)
            Db = F(1, 20)
            assert Q+D+Qb+Db > L
            paid = Q/2+D-C*H*H+3*Qb/4-H*H
            assert paid >= (Q+D+Qb+Db)/4+H*H
            checked += 1
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("primitive", signed_primitive())
    print("opposite-label checks, deep and escape", radial())
    print("projected square prefixes", projection())
    print("budget cuts", cuts())
