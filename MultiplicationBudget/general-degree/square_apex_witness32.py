"""Two other regular A lifts at the common fold and B/C miss in SQUARE-APEX-32."""

import sympy as sp
from flint import arb, arb_mat, ctx, fmpq

from negative_a32 import acontrols

seeds = [
    [19556, 17843, 51908, -44477, -1009835, 828015, 390670],
    [42833, -26074, 118889, -100690, -228756, 52757, 363179],
]


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 260
    variables, entries = acontrols()
    j, g, f, W, d, V, *others = variables
    t = sp.Symbol("t")
    cols = j, g, f, W, d, V, t
    scaled = {key: 0 for key in others[:6]}
    vals = ["0", "843/1156", "15/289", "15/2312", "15/4624", "3/4624"]
    scaled.update(
        {
            a: sp.Rational(b) * t**i
            for i, (a, b) in enumerate(zip(others[6:], vals, strict=True), 1)
        }
    )
    E = [a.xreplace(scaled) for a in entries]
    rows = [E[0], E[2], W * E[9] - V * E[10], E[4], E[6], E[5], E[1]]
    polys = rows + [p.diff(v) for p in rows for v in cols] + [E[7], E[12], E[13]]
    terms = [
        [
            (fmpq(str(c)), [(i, k) for i, k in enumerate(ex) if k])
            for ex, c in sp.Poly(p, *cols).terms()
        ]
        for p in polys
    ]

    def evaluate(X):
        def single(term):
            v = arb(term[0])
            for i, p in term[1]:
                v *= X[i] ** p
            return v

        vals = [sum(map(single, P), arb(0)) for P in terms]
        return arb_mat(7, 1, vals[:7]), arb_mat(7, 7, vals[7:56]), vals[56:]

    for seed in seeds:
        x = [arb(a) / 10**5 for a in seed]
        for _ in range(6):
            y, J, _ = evaluate(x)
            delta = J.solve(y)
            x = [(a - delta[i, 0]).mid() for i, a in enumerate(x)]
        y, J, _ = evaluate(x)
        B = J.inv().mid()
        r = arb(2) ** (-80)
        box = [z + arb(0, r) for z in x]
        _, JJ, (n, T, L) = evaluate(box)
        err = B * y
        mat = B * JJ
        for i in range(7):
            assert abs(err[i, 0]) < r / 4
            assert sum(abs(mat[i, k] - int(i == k)) for k in range(7)) < arb(1) / 4
        J0, _G0, F0, W0, D0, V0, T0 = box
        assert T0 > 0 and J0 > 0
        assert abs(J0 - arb(seed[0]) / 10**5) < arb(1) / 10000
        lam = n / (2 * V0 * W0)
        guards = [
            V0,
            W0,
            n,
            T + lam * L,
            T + 8 * lam * (F0 * V0 + D0 * W0) + 6 * V0 * W0 * lam**2,
        ]
        assert min(map(abs, guards)) > arb(1) / 10**6
        print(
            "j within 1/10000 of",
            seed[0],
            "/ 100000, radius 2^-80, residual < r/4, derivative norm < 1/4",
        )
    print("All guards exceed 10^-6 in magnitude. PASS")


if __name__ == "__main__":
    main()
