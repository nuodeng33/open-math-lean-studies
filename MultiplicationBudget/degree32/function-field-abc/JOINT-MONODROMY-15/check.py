"""MF-25. Conormal supports and 12 simple ordered lifts on the C normal slice.

Use J44AA and J44AK in this tree. The sign walls at infinity use
degree32/synthesis plus a_exchange/boundary_chart from ebd7f530.
"""

import math
import runpy
from pathlib import Path

import sympy as sp
from flint import nmod_mat

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

ROOT = Path(__file__).resolve().parents[1]
TAGS = [3, *range(5, 31)]


def finite_folds():
    polar = runpy.run_path(str(ROOT / "J44AA" / "verify-joint-polar.py"))
    assert list(polar["tags"]) == TAGS
    for key, p, z, target in (
        ("A", 65521, 547, 53955),
        ("B", 65539, 15023, 33538),
        ("C", 65521, 42182, 8294),
    ):
        a, b, _ = polar["witness"](key, [i * i % 13 - 5 for i in range(1, 28)])
        mat = nmod_mat(
            [[int(a[i, j] + z * b[i, j]) % p for i in range(27)] for j in range(27)], p
        )
        k, h = mat.nullspace()
        assert h == 1
        product = math.prod(int(k[j, 0]) for j in range(27)) % p
        print(key, "finite conormal product", product)
        assert product == target


def sign_walls():
    import ac_flag_signs as af
    from c_wall_duals import normal

    c = normal(1)
    assert math.prod(c[j] for j in TAGS) % 101 == 26
    a, _, _ = af.joint(1, af.Q(3))
    rows = [
        list(map(af.red, af.aval(af.Y.derivative(i), a)[:31])) for i in range(2, 32)
    ]
    reduced, pivots = af.reduced(rows, 31)
    (free,) = set(range(31)) - set(pivots)
    ell = [1 if i == free else -reduced[pivots.index(i)][free] % 101 for i in range(31)]
    assert all(sum(u * v for u, v in zip(r, ell, strict=True)) % 101 == 0 for r in rows)
    support = [11, *range(13, 31)]
    assert [i for i, u in enumerate(ell) if u] == support
    assert math.prod(ell[j] for j in support) % 101 == 67
    print("A and C sign wall products", 67, 26)


def zero_section(data):
    for key, expected in zip("ABC", (78, 100, 95), strict=True):
        g = data["chart"](key)[0]
        v = [(23 * i + 19 * i * i) % 103 - 51 for i in range(27)] + [0]
        if key == "A":
            v[3], v[4] = -v[8], -v[9]
        else:
            v[0] *= 2
            v[1] *= 2
            v[7], v[8] = -v[0] // 2, -v[1] // 2
        rows = [data["coef"](g, i) for i in TAGS]
        assert not rows[-1](*v) and not rows[-2](*v)
        J = nmod_mat(
            [[int(f.derivative(j)(*v)) % 101 for j in range(27)] for f in rows], 101
        )
        assert int(J.det()) == expected
        print(key, "Y29 = Y30 = 0, Jacobian mod 101", expected)


def c_lower():
    # Form the tangent quotient directly from the 27 ordered outputs.
    p = 101
    data = runpy.run_path(str(ROOT / "J44AK" / "verify-joint-scalar.py"))
    zero_section(data)
    chart, coef = data["chart"], data["coef"]
    g, _, _, flip = chart("C")
    assert flip == [17, 18, 19, 20]
    src = [
        (23 * i + 19 * i * i) % 103 - 51 if i not in flip else 0 for i in range(27)
    ] + [0]
    fs = [coef(g, i) for i in TAGS]
    assert all(not f.derivative(k)(*src) for f in fs for k in flip)
    tangent = nmod_mat(
        [
            [int(f.derivative(k)(*src)) % p for f in fs]
            for k in range(27)
            if k not in flip
        ],
        p,
    )
    L, h = tangent.nullspace()
    assert h == 4
    u, v, w = sp.symbols("u v w")
    vector = [1, u, v, w]
    forms = []
    for a in range(h):
        form = 0
        for i, k in enumerate(flip):
            for j, l in enumerate(flip):
                c = sum(
                    int(L[t, a]) * int(f.derivative(k).derivative(l)(*src))
                    for t, f in enumerate(fs)
                )
                form += ((c * pow(2, -1, p)) % p) * vector[i] * vector[j]
        forms.append(sp.Poly(form, u, v, w, modulus=p).as_expr())
    # Verify proposed directions without relying on the search or a basis computation.
    U = 29 * w**5 + 44 * w**4 + 20 * w**3 - 4 * w**2 + 20 * w + 9
    V = -21 * w**5 - 2 * w**4 + 25 * w**3 - 27 * w**2 + 18 * w + 18
    N = sp.Poly(
        w**6 + 21 * w**5 + 35 * w**4 - 25 * w**3 - 31 * w**2 + 50 * w - 4, w, modulus=p
    )
    assert N.is_sqf

    def at(poly):
        return sp.Poly(poly.subs({u: U, v: V}), w, modulus=p) % N

    assert all(at(f).is_zero for f in forms[1:])
    assert at(forms[0]).gcd(N).degree() == 0
    J = sp.Matrix(forms[1:]).jacobian((u, v, w)).det()
    assert at(J).gcd(N).degree() == 0
    print(
        "C tangent rank",
        tangent.rank(),
        "simple directions",
        N.degree(),
        "ordered lifts",
        2 * N.degree(),
    )


if __name__ == "__main__":
    finite_folds()
    sign_walls()
    c_lower()
