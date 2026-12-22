"""Check the exceptional first-prefix guard from the raw products over Q[Z,U]."""

import sympy as sp

from ninth44_physical import prefix, terms


def main():
    x = list(sp.symbols("x0:35"))
    x[0] = sp.Integer(0)
    Z, U, A, B, C = sp.symbols("Z U A B C")
    H, T, *_ = prefix(x, Z, U, (0, 0, 0))
    one, two, E, F0 = terms(x, Z, U, H, T)

    def zpoly(p):
        return sp.Poly(p, Z, domain="EX")

    def arm(pair):
        S, R, d = pair
        return zpoly(T + S) * zpoly(H + R), zpoly(T + S) * zpoly(T - d * H)

    V, L = arm(one)
    W, M = arm(two)
    m, t = x[19:21]
    G = t * V + (1 - t) * W + zpoly(F0)
    F = m * (V - W) + zpoly(E)

    def level(X, Y, i):
        return sum(X.nth(k) * Y.nth(i - k) for k in range(i + 1))

    def reduce_u(p):
        c = sp.Poly(p, U, domain="EX")
        return c.rem(sp.Poly(U**4 - A * U**2 - B * U - C, U, domain="EX"))

    def entry(V, i):
        return sp.expand(reduce_u(V).nth(i))

    def zero(z):
        assert sp.expand(z) == 0

    v = x[4]
    assert F.degree() <= 4
    zero(entry(level(F, G, 7), 3) - v * entry(level(F, G, 8), 2) / 3)
    O = (1 - t) * L + t * M
    a = entry(level(O, G, 10), 0)

    def K(slot):
        i, j = divmod(slot, 4)
        return entry(level(O, G, i) - a * level(G, G, i), j)

    def avg(i):
        return t * x[i] + (1 - t) * x[i + 7]

    r, u, p = map(avg, (9, 10, 11))
    b, j, k = x[1:4]
    zero(K(38) - (3 * b + u - 2 * v**2 / 3))
    zero(K(37) - (3 * j + p - 7 * r * v / 3))
    zero(K(35) - (3 * k + b * v - u * v + 8 * v**3 / 27))
    sub = {
        b: 2 * v**2 / 9 - u / 3,
        j: 7 * r * v / 9 - p / 3,
        k: 4 * u * v / 9 - 14 * v**3 / 81,
    }
    obs = u * (2 * p - 14 * r * v / 3) + v**2 * (70 * r * v / 27 - 7 * p / 3)
    zero((K(31) - v * K(34) / 3).subs(sub) + 2 * obs / 3)
    print(
        "At h = 0, U^4 = AU^2 + BU + C: one low identity, three divided rows and the nonzero-guard formula checked."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
