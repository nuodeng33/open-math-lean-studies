"""Exact checks for VERTICAL-LINES-32. Run with Python -B from a git checkout."""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions.")

PIN = "ebd7f53001554bc0566b20fc881f3adabeaf2797"
HERE = Path(__file__).resolve().parent
a, l = sp.symbols("a l")
c = sp.symbols("c0:14")


def upstream():
    repo = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE
    files = ["a_exchange/boundary_chart/" + n + ".py" for n in ("model", "polynomial")]
    files += [
        "synthesis/a_" + n + ".py"
        for n in (
            "shift_high",
            "shift_zero",
            "joint_certificate",
            "linear_head",
            "linear_endpoint",
            "vertical_degree",
            "finite_flag",
        )
    ]
    with TemporaryDirectory(prefix="six-vertical-", dir=HERE) as tmp:
        root = Path(tmp)
        for name in files:
            dest = root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            obj = f"{PIN}:MultiplicationBudget/degree32/{name}"
            dest.write_bytes(
                subprocess.check_output(["git", "cat-file", "blob", obj], cwd=repo)
            )
        old_path = list(sys.path)
        try:
            sys.path.insert(0, str(root / "synthesis"))
            import a_vertical_degree as av

            assert Path(av.__file__).resolve().parent == root / "synthesis"
            return av
        finally:
            sys.path[:] = old_path


def chart():
    av = upstream()
    P, Q, D, B = av.critical()
    S = av.S
    # Solve the old triangular graph for S_6, S_4, S_3 at fixed l and A.
    args = list(av.ctx.gens())
    args[13] = P / 2 + S[6]
    args[11] = (-D / 2 + S[4]).compose(*args)
    args[10] = (-B / 2 + S[3]).compose(*args)
    assert not any(pp.compose(*args) for pp in (P, D, B))
    assert Q.compose(*args).derivative(12) == 1
    f, g, j = args[13] - S[6], args[11] - S[4], args[10] - S[3]
    # Descending coefficients of Y^(1/4) through order 13.
    flags = list(av.ctx.gens())
    new = [av.one, av.zero] + [av.ctx.gen(i + 7) for i in range(2, 14)]
    for i in range(2, 14):
        flags[23 - i] = sum(new[h] * new[i - h] for h in range(i + 1))
    flags[6] = av.a + flags[21] / 4
    assert av.names[6] == a and av.names[3] == l

    def conv(p):
        v = av.symbols(p.compose(*flags))
        return sp.expand(v.xreplace({av.names[i + 7]: c[i] for i in range(2, 14)}))

    return conv(f), conv(g - S[14] * f / 2), conv(j - S[13] * f / 2)


def leading(p, degree):
    out = 0
    for (i, j), v in sp.Poly(p, a, l).terms():
        assert 2 * i + j <= degree
        if 2 * i + j == degree:
            out += v * a**i
    return out


def signs(poly, tests, rows):
    # Each open interval brackets a simple real root of poly.
    # Every requested sign is certified on the whole closed interval.
    assert len(rows) == sp.degree(poly, a)
    data = [sp.Poly(p, a, domain=sp.QQ) for p in [poly, *tests]]
    upper = -sp.oo
    for lo, hi, symbols in rows:
        lo, hi = sp.Rational(lo), sp.Rational(hi)
        assert upper <= lo < hi and len(symbols) == len(tests)
        upper = hi
        assert data[0].eval(lo) * data[0].eval(hi) < 0
        for t, sym in zip(data[1:], symbols):
            assert t.eval(lo) * t.eval(hi) > 0 and t.count_roots(lo, hi) == 0
            assert (t.eval(lo) > 0) == (sym == "+")


def check():
    F, G, J = chart()
    h, k, b, r, d = c[9:14]
    assert sp.expand(F.subs(a, 0) + 2 * h * l + 2 * k) == 0
    assert sp.expand(G.subs(a, 0) + 2 * h * l**3 + 2 * r) == 0
    assert (
        sp.expand(
            J.subs(a, 0)
            + 6 * h * l**4
            - c[2] * h * l**2
            - (8 * l**2 - c[2]) * b
            + 2 * d
        )
        == 0
    )
    A = 6 * a + 3 * l**2
    Fa, Fl = sp.diff(F, a), sp.diff(F, l)
    assert sp.expand(sp.diff(G, a) - A * Fa - 6 * l * Fl) == 0
    assert sp.expand(sp.diff(G, l) - A * Fl - 6 * l * a * Fa) == 0
    assert sp.expand(sp.diff(F, l, 2) - a * sp.diff(F, a, 2)) == 0
    phi = 4 * (l**8 + sum(c[j] * (-l) ** (8 - j) for j in range(2, 9)))
    assert sp.expand(Fa.subs(a, 0) - phi) == 0
    assert (
        sp.expand(
            F
            + 2 * k
            + 2 * h * l
            - sum(
                a ** (n + 1)
                * sp.diff(phi, l, 2 * n)
                / (sp.factorial(n) * sp.factorial(n + 1))
                for n in range(5)
            )
        )
        == 0
    )
    reverse = {l: -l, **{ci: -ci for ci in c[3::2]}}
    assert all(sp.expand(p.xreplace(reverse) - p) == 0 for p in (F, G))
    for p, slopes in zip(
        [F, G, J],
        [
            (4 * a, -2 * l, -2, 0, 0, 0),
            (12 * a * (l * l + a), -12 * a * l - 2 * l**3, 0, 0, -2, 0),
            (
                4 * a * (4 * l**3 - 18 * a * l - c[2] * l),
                None,
                0,
                8 * l**2 - 6 * a - c[2],
                0,
                -2,
            ),
        ],
    ):
        for ci, z in zip(c[8:], slopes):
            if z is not None:
                assert sp.expand(sp.diff(p, ci) - z) == 0
    print("Quartic coordinates, two first derivatives, PDE and axis data verified.")
    f, g, j = [leading(p, w) for p, w in zip((F, G, J), (10, 12, 13))]
    assert f == 56 * a**5 + 560 * a**4 + 560 * a**3 + 112 * a**2 + 4 * a
    assert (
        g == 280 * a**6 + 4200 * a**5 + 7560 * a**4 + 3472 * a**3 + 444 * a**2 + 12 * a
    )
    assert (
        j
        == -5040 * a**6
        - 23520 * a**5
        - 16800 * a**4
        - 1344 * a**3
        + 312 * a**2
        + 16 * a
    )
    signs(
        sp.cancel(f / a),
        [sp.diff(f, a), g, j],
        [
            ("-8.90177", "-8.90176", "+--"),
            ("-.84452", "-.84451", "-++"),
            ("-.20806", "-.20805", "+--"),
            ("-.04567", "-.04566", "-+-"),
        ],
    )
    t = sp.Symbol("t")
    z = sp.Symbol("z")
    for p, w, e in zip(
        (F, G, J), (1, 3, 4), (4 * z - 2 * h, 12 * z - 2 * h, 16 * z - 6 * h)
    ):
        term = sp.expand((p * t**w).subs({a: z * t**7, l: 1 / t}))
        assert sp.Poly(term, t).nth(0) == e
    print("Four negative ends and the fifth finite-scale expansion verified.")
    r0 = sp.Symbol("r0")
    fp, gp = [
        sp.Poly(p.subs(a, (4 * l * l - r0) / 3), l) for p in (F + 2 * k, G + 2 * r)
    ]
    assert fp.degree() == 10 and gp.degree() == 12 and not fp.nth(9)
    assert sp.diff(fp.nth(1), h) == -2
    sample = {q: 0 for q in c}
    sample.update({h: -1, k: 1, r: 1})
    f0, g0 = [p.xreplace(sample) for p in (F, G)]
    res = sp.Poly(sp.resultant(f0, g0, a), l)
    assert res.degree() == 51 and res.gcd(res.diff()).degree() == 0
    assert len(res.intervals()) == 5
    slope = sp.Poly(
        sp.resultant(
            fp.as_expr().xreplace(sample) - 2, gp.as_expr().xreplace(sample) - 2, l
        ),
        r0,
    )
    assert slope.degree() == 51 and slope.gcd(slope.diff()).degree() == 0
    print("Sharp test h=-1, k=r=1. 51 simple l values, five real, 51 distinct slopes.")


if __name__ == "__main__":
    check()
