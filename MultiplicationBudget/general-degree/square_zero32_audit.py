"""Direct slot and Sylvester checks for the two special reductions at a quartic square."""

from itertools import permutations

import sympy as sp
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx

from negative_a32 import acontrols


def det(rows, zero):
    out = zero
    for order in permutations(range(7)):
        if any(not row[i] for row, i in zip(rows, order, strict=True)):
            continue
        inv = sum(a > b for i, b in enumerate(order) for a in order[:i])
        prod = (-1) ** inv
        for row, i in zip(rows, order, strict=True):
            prod *= row[i]
        out += prod
    return out


def norm():
    r = fmpq_mpoly_ctx.get(("a", "q", "A", "B", "D", "b", "c", "w", "x", "y"))
    a, q, A, B, D, b, c, w, x, y = r.gens()
    zero = r.constant(0)
    T = w + q * (b + 3 * a)
    F = w * a + q * (b * a + c + 3 * a * a / 2) + 3 * q * q / 8 - x
    L = a**4 + A * a * a + B * a + D + q * (3 * a * a / 2 + A / 4) + q * q / 8
    Z = y - A * w - q * (b * (a * a - q / 4) + 2 * c * a) - T * (a * a + q / 2)
    R = Z * Z - T * T * L

    def shifts(f, n):
        cts = [zero] * (n + 1)
        for (i, *powers), v in f.terms():
            cts[n - i] += r.from_dict({(0, *powers): v})
        return [[zero] * i + cts + [zero] * (5 - n + 1 - i) for i in range(7 - n)]

    norm, rem = divmod(det(shifts(F, 2) + shifts(R, 5), zero), q**2)
    assert not rem and len(norm) == 1236 and norm.degrees()[1] == 13
    assert norm[0, 13, 0, 0, 0, 0, 0, 0, 0, 0] == Q(19683, 8192)
    rf = (w * y - A * w * w - x * x) ** 2 - (
        x**4 + A * x * x * w * w + B * x * w**3 + D * w**4
    )
    assert norm.subs({1: 0}) == -3 * b * w**3 * rf
    print("Seven by seven norm, its 1236 terms and both end coefficients verified.")
    for ctr, k in [((3, -2, 1), 4), ((2, 1, -3), 2)]:
        observed = []
        for lab in [
            (2, 1, 1, 3, 2),
            (-2, 1, 1, 3, 2),
            (-2, 1, 1, 3, 30),
            (-2, 1, -1, 3, 30),
            (1, 2, -1, 1, 100),
        ]:
            p = norm.subs(dict(enumerate(ctr + lab, 2)))
            coeff = [
                sp.Rational(str(p[0, i, 0, 0, 0, 0, 0, 0, 0, 0]))
                for i in range(13, -1, -1)
            ]
            zz = sp.Poly.from_list(coeff, gens=sp.Symbol("q"))
            assert zz.gcd(zz.diff()).degree() == 0
            observed.append(zz.count_roots(0, sp.oo))
        assert observed == [k, k - 1, 0, 1, 2]
        print(ctr, "positive roots", observed)


def slots():
    variables, e = acontrols(square=True)
    j, g, f, W, d, V, *layer, b, c, w, x, y, z, alpha, eta, rho = variables
    a, q, A, B, D, G, t, r = sp.symbols("a q A B D G t r")
    first = sp.Matrix(e[:2]).jacobian([f, W]).subs({f: 0, W: 0}).applyfunc(sp.expand)
    second = sp.Matrix(e[2:4]).jacobian([d, V]).subs({f: 0, W: 0}).applyfunc(sp.expand)
    assert first == second and not first.free_symbols.intersection([V, d, *layer])
    assert sp.expand(first.det().diff(z) + 4 * j**3 + (2 * alpha + 3) * j + eta) == 0
    change = {
        j: a * t,
        g: (G + A) * t * t,
        alpha: A * t**2,
        eta: B * t**3,
        rho: D * t**4,
        **{p: p * t**i for i, p in enumerate([b, c, w, x, y, z], 1)},
    }
    T = w + q * (b + 3 * a)
    F = w * a + q * (b * a + c + 3 * a * a / 2) + 3 * q * q / 8 - x
    L = a**4 + A * a * a + B * a + D + q * (3 * a * a / 2 + A / 4) + q * q / 8
    Z = y - A * w - q * (b * (a * a - q / 4) + 2 * c * a) - T * (a * a + q / 2)
    M = G - a * a - q / 2
    for u, v in zip(
        e[4:7],
        [-(t**4) * F, -(t**5) * (T * M - Z), t**7 * T * (M**2 - L) / 2],
        strict=True,
    ):
        assert (
            sp.cancel(u.xreplace({f: 0, W: 0}).xreplace(change) - v.subs(q, t**-2)) == 0
        )
    print(
        "Two horizontal blocks and three scalar equations from the univariate slot model."
    )
    e = [p.subs({z0: 0 for z0 in layer}).expand() for p in e]
    cut = {
        alpha: r**2 - 6 * j * j - sp.Rational(3, 2),
        eta: -j * (2 * r * r - 8 * j * j),
        g: r * r - 5 * j * j - 1,
        W: r * f,
    }
    E = [v.xreplace(cut).expand() for v in e]
    beta = (1 - 2 * r * r) / 4
    omega = 4 * j * r * r + 3 * j + 2 * r**3
    assert E[0] == E[2] == 0
    assert (
        sp.expand(E[10] - beta * f) == sp.expand(E[9] - beta * d + omega * f * f) == 0
    )
    for i, lab in [(4, x), (5, y), (11, z), (7, w)]:
        assert E[i].diff(lab) == (-sp.S.Half if i == 7 else 1)
    assert (
        sp.expand(
            E[8]
            - (-12 * j**4 + 4 * j * j * r * r + 6 * j * j - r * r - 4 * rho + 1) / 4
        )
        == 0
    )
    print("All H=0 identities and the four free labels checked.")
    for sign in [1, -1]:
        r0 = sign * sp.sqrt(2) / 2
        spec = {j: -r0 / 5, r: r0, rho: sp.Rational(819, 5000)}
        assert all(E[i].xreplace(spec).expand() == 0 for i in [0, 2, 8, 9, 10])
        # Differentiate before fixing the scale, with raw variables as in the slot model.
        subs = {
            **change,
            j: j,
            g: g,
            alpha: -28 * t**2 / 25,
            eta: 21 * r0 * t**3 / 125,
            rho: 819 * t**4 / 5000,
        }
        vals = {
            t: 1,
            j: -r0 / 5,
            g: -sp.Rational(3, 5),
            f: r0,
            W: sp.S.Half,
            d: 0,
            V: 1,
            b: 0,
            c: 0,
            w: 0,
            x: -sp.Rational(159, 200),
            y: 317 * r0 / 250,
            z: sp.Rational(2113, 2500),
        }
        M0 = sp.Matrix([u.xreplace(subs) for u in e[:7]])
        assert all(el.xreplace(vals).expand() == 0 for el in M0)
        J = M0.jacobian([f, W, d, V, j, g, t]).xreplace(vals).applyfunc(sp.expand)
        assert sp.expand(J.det(method="berkowitz") - 38324223 * r0 / 31250000) == 0
    print("Both nonsingular determinant examples at the exceptional shape checked.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    norm()
    slots()
