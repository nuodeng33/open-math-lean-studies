"""Exact identities for the parabolic uniformity test in degree 32.

Use only the Python standard library and python-flint.
No floating point and no sample specialization.
"""

from math import comb

from flint import fmpq_mpoly_ctx


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    k = 8
    n = 4 * k
    names = [
        "X",
        "Z",
        "a",
        "b",
        "c",
        "t",
        "r",
        "u",
        "e3",
        "e4",
        "d",
        "p27",
        "p28",
        "p29",
        "p30",
        "p31",
        "p32",
    ]
    ring = fmpq_mpoly_ctx.get(names, ordering="lex")
    X, Z, a, b, c, t, r, u, e3, e4, d, p27, p28, p29, p30, p31, p32 = ring.gens()
    ix = names.index

    def coeff(f, name, m):
        j = ix(name)
        return ring.from_dict(
            {e[:j] + (0,) + e[j + 1 :]: q for e, q in f.terms() if e[j] == m}
        )

    def parity(f):
        return all(e[ix("b")] or e[ix("u")] for e in f.monoms())

    def dy(f, name):
        return f.derivative(ix(name))

    def at(f, **kw):
        return f.subs({ix(name): v for name, v in kw.items()})

    # u is 1/R, t is the bounded correction variable.
    # Only the top six entries affect gamma or Delta.
    p = [p32 + t, p31 + t, p30, p29, p28, p27 + t**2]
    z = X**4 + a * X**2 + b * X + c
    power = z**k
    base = [coeff(power, "X", n - i) for i in range(6)]
    assert base == [1, 0, k * a, k * b, k * c + comb(k, 2) * a**2, k * (k - 1) * a * b]
    q = [v + r * f * u**i for i, (v, f) in enumerate(zip(base, p, strict=True))]
    lam = q[0]
    shift = -q[1] / n  # translation is shift / lam
    # Y[n-i] = top[i]/lam**i for every 1<=i<=5.
    top = [ring.constant(1)]
    for i in range(1, 6):
        v = comb(n, i) * shift**i
        for j in range(1, i + 1):
            v += comb(n - j, i - j) * q[j] * shift ** (i - j) * lam ** (j - 1)
        top.append(v)
    assert top[1] == 0
    gamma = top[3]
    delta = top[5] - (k - 1) * top[2] * top[3] / k
    assert at(gamma, r=0) == k * b
    assert at(delta, r=0) == 0
    assert dy(delta, "p27") == r * u**5 * lam**4
    assert delta.degrees()[ix("t")] == 6
    assert coeff(delta, "t", 6) == r**5 * u**5
    assert coeff(coeff(delta, "r", 1), "t", 2) == u**5
    print("Delta denominator lambda^5, numerator t^6 coefficient r^5/R^5")
    print("Delta linearization in r, coefficient of t^2 = 1/R^5")

    # Verify the two derivatives in the small-odd regime at b=0
    # including the orders of the remainders in r and u=1/R.
    assert parity(gamma) and parity(delta)
    T = (n - 2) * k * a
    D = 2 * k * (k - 1) * (2 * c - k * a * a)
    for v in (
        gamma - k * b * lam**3 + r * u * p[1] * T / n,
        delta + r * u * p[1] * D / n,
    ):
        for ex in v.monoms():
            i, j, h = (ex[ix(name)] for name in ("r", "u", "b"))
            assert i >= 1 and (h >= 1 or j >= 2 or (i >= 2 and j >= 1))
    print("odd remainder in (r*b, r/R^2, r^2/R)")
    print("translation derivatives:", T, ",", D)

    # Every other odd coefficient of degree >=5 is O(|b|+r/R).
    # Check this on the centered substitution, allowing independent
    # (bounded) coefficients in every lower position. Each lower
    # perturbation term carries r/R or a positive power of the shift.
    # Set the shift equal to r*u*d, allowing arbitrary bounded d.
    # Z marks the independent perturbation entries in this test.
    shifted = X + r * u * d
    y = (shifted**4 + a * shifted**2 + b * shifted + c) ** k + r * sum(
        (u * Z) ** j * shifted ** (n - j) for j in range(n + 1)
    )
    for e in y.monoms():
        if e[ix("X")] % 2 == 1 and e[ix("X")] >= 5:
            assert e[ix("b")] or (e[ix("r")] and e[ix("u")])
    print("every odd slot above degree three belongs to (b,r/R)")

    # The low addition e_i (R X+d)^i contributes R^3(e3+4*d*e4).
    raw = e3 * (Z * X + d) ** 3 + e4 * (Z * X + d) ** 4
    assert coeff(raw, "X", 3) == Z**3 * (e3 + 4 * d * e4)
    print("translated readout: (e3+4 shift*e4)/(lambda R^29)")

    # Ordinary division in the frame X^4=Z-a X^2-b X-c.
    relation = z - Z
    trial = (X**n - power) % relation
    layer3 = coeff(trial, "X", 3)
    c0 = coeff(layer3, "Z", 6)
    c1 = coeff(layer3, "Z", 5)
    assert c0 == k * (k - 1) * a * b
    assert c1 == 56 * b * (9 * a**3 - 6 * a * c - b**2)
    assert at(c1, a=0) == -comb(k, 3) * b**3
    assert at(coeff(delta, "r", 1), u=0) == c0 * p[0]
    print("cubic projection onto Z^6 and Z^5:", c0, ",", c1)
    # The first variation of a moving matched quartic is invisible
    # in this layer. Test all three independent changes at once.
    var = k * z ** (k - 1) * (p29 * X**2 + p30 * X + p31)
    assert not coeff(var % relation, "X", 3)
    print("quartic variation has zero first-order cubic layer")
    print("PASS")


if __name__ == "__main__":
    main()
