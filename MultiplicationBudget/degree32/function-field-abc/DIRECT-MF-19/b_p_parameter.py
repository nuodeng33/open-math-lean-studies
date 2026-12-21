"""Even leading parameter m. Exact residue and stationarity identities.

The raw convolution is shared with b_angle_even. In this file a is the
quotient alpha and z is its final proportionality multiplier. The symbols
u,v,w,s,t,d,e after shifts are the translated variables of B-P-PARAMETER.
"""

import os
import shlex
import subprocess
import tempfile
from pathlib import Path

import sympy as sp
from b_angle_even import C3, C5, C6, W3, W5, W6, F, d, e, k, m, o, s, t, u, v, w
from b_angle_even import l as ell

prime = 65521
a, z = sp.symbols("a z")
variables = [u, v, w, s, t, d, e, a, m]
even = [t, s, w, v, u]
ff = [
    sp.expand(r0.subs(o, 22 - 20 * a - 2 * m))
    for r0 in F[:8]
    + [W6 - z * C6, W5 - z * C5, W3 - ell * W6 - k * W5 - z * (C3 - ell * C6 - k * C5)]
]
cols = (t, e, s, w, d, v, u)


def original():
    fpol = sp.Poly(sum(q1 * ff[i] for i, q1 in enumerate(cols)), *cols)
    fraw = sp.Poly.from_dict(
        {kx: z1 / sum(kx) for kx, z1 in fpol.terms()}, *cols
    ).as_expr()
    assert all(not sp.expand(fraw.diff(y) - fx) for y, fx in zip(cols, ff))
    return fraw


# Fixed-flag translation, followed by the triangular normal form.
shift = {
    v: v + 2 * u + sp.Rational(1, 3),
    d: d + (2 * m + 2) * u + m - 3,
    w: w - 3 * v - 15 * u - 1,
    s: s + 12 * u**2 + 3 * u * v + 24 * u + 3 * v - 3 * w + 4,
    e: 60 * a + 3 * d * u + 3 * d + e + m * w + 4 * m + 12 * u**2 + 24 * u - 3 * w - 40,
    t: t
    - 2 * u**3
    - 36 * u**2
    + 3 * u * w
    - 14 * u
    + 3 * v**2 / 2
    + 3 * w
    - sp.Rational(17, 3),
}
phi = sp.expand(original().xreplace(shift))
G = sp.expand(phi.coeff(t, 1) - 2 * s * e)
C = sp.expand(phi.coeff(s, 2).subs(e, 0))
P = sp.expand(phi.coeff(s, 1).subs(e, 0))
Q = sp.expand(phi.coeff(e, 1).subs(s, 0))
J = phi.subs({s: 0, e: 0, t: 0})
assert (
    sp.expand(
        phi
        + 20 * a * t * t
        - t * (2 * s * e + G)
        - C * s * s
        - s * P
        - e * Q
        - J
        - 3 * s * s * e
        + ell * s**3 / 3
    )
    == 0
)
assert sp.Poly(phi, d, e, a, m).total_degree() == 1
q7 = sp.expand(ff[7].xreplace(shift))
r2, r1, r0 = [sp.expand(x0.xreplace(shift).subs(z, 0)) for x0 in ff[8:]]
S2, S1, S0 = [-sp.expand(x0.xreplace(shift)).coeff(z) for x0 in ff[8:]]
assert [S0, S1, S2] == [60 * a + 20 * m + 120 * u - 100, -3 * d, -3 * v]
rs = (r0, r1, r2)
sv = (S0, S1, S2)
M5 = sp.expand(S2 * r1 - S1 * r2)
M3 = sp.expand(S2 * r0 - S0 * r2)
perp = sp.expand(S1 * r0 - S0 * r1)
Frest = sp.expand(phi + 20 * a * t * t - t * (2 * s * e + G))
L = []
for k0, (coord, c0) in enumerate(zip((u, v, d), (u + 12, 2, 0))):
    num = sp.expand(rs[k0] + G.diff(coord) - c0 * q7)
    assert num.subs(a, 0) == 0
    L.append(sp.cancel(num / a))
assert sp.expand(G.diff(w) + q7 - a * (100 - 20 * m - 120 * u - 20 * a)) == 0


def head(poly, weights, gens=variables):
    p0 = sp.Poly(sp.expand(poly), *gens)

    def wt(term):
        return sum(x * y for x, y in zip(term, weights))

    top = max(wt(t0) for t0 in p0.monoms())
    return top, sp.Poly.from_dict(
        {f0: v0 for f0, v0 in p0.terms() if wt(f0) == top}, *gens
    ).as_expr()


def unit(name, polys, letters, large=False, powers=()):
    order = tuple(letters)
    rows = []
    for g1 in polys:
        if g1 == 0:
            continue
        num, den = sp.Poly(g1, *order).clear_denoms()
        assert int(num) % prime
        if den.total_degree() == 0 and int(den.as_expr()) % prime:
            return
        rows.append(str(den.as_expr()).replace("**", "^").replace(" ", ""))
    assert rows
    with tempfile.TemporaryDirectory(dir=Path.cwd(), prefix="bpm-") as tmp:
        src = Path(tmp) / "system.in"
        dst = Path(tmp) / "system.out"
        src.write_bytes(
            (
                ",".join(map(str, order))
                + "\n"
                + str(prime)
                + "\n"
                + ",\n".join(rows)
                + "\n"
            ).encode()
        )
        cmd = shlex.split(os.environ.get("MSOLVE_CMD", "msolve"))
        args = [
            "-l",
            "1",
            "-t",
            "2" if large else "1",
            "-g",
            "2" if powers else "1",
            "-d",
            "4",
            "-c",
            "0",
        ]
        if large:
            args.extend(["-m", "7200"])
        args.extend(
            [
                "-f",
                src.relative_to(Path.cwd()).as_posix(),
                "-o",
                dst.relative_to(Path.cwd()).as_posix(),
            ]
        )
        subprocess.run(cmd + args, check=True)
        out = "".join(
            x.strip() for x in dst.read_text().splitlines() if not x.startswith("#")
        )
        if not powers:
            assert out == "[1]:", (name, out[:120])
        else:
            assert out[0] == "[" and out.endswith("]:")
            # Reduce only the small returned bases over the residue field.
            syms = {str(i): i for i in order}
            basis = []
            for st in out[1:-2].split(","):
                expr = sp.Integer(0)
                for term in st.replace("-", "+-").split("+"):
                    if not term:
                        continue
                    factors = term.split("*")
                    mon = sp.Integer(factors[0])
                    for fac in factors[1:]:
                        key, power = fac.split("^")
                        mon *= syms[key] ** int(power)
                    expr += mon
                basis.append(expr)
            gg = sp.groebner(basis, *order, modulus=prime)
            for z0 in powers:
                assert gg.reduce(z0)[1] == 0, (name, z0)
    print(name, "radical constraints" if powers else "unit ideal", flush=True)


def initial_cases():
    unit(
        "affine vertical",
        ff[:8] + [q.coeff(z) for q in ff[8:]],
        [m, e, d, t, s, w, v, u, a],
    )
    unit("affine all m", ff, [m, e, d, t, s, w, v, u, a, z], True)

    # Only the odd data tend to infinity.
    def inf(q0):
        return sp.expand(q0 - q0.subs({m: 0, d: 0, e: 0}))

    lim = [fx if i in [1, 4, 8] else inf(fx) for i, fx in enumerate(ff)]
    unit(
        "affine m infinite", [r0.subs(m, 1) for r0 in lim], [e, d, t, s, w, v, u, a, z]
    )
    unit(
        "affine d infinite",
        [r0.subs({m: 0, d: 1}) for r0 in lim],
        [e, t, s, w, v, u, a, z],
    )
    unit("affine e infinite", [r0.subs({m: 0, d: 0, e: 1}) for r0 in lim[:7]], even)


def first():
    p0 = sp.Symbol("x")
    i0 = sp.Symbol("c")
    B0 = 1 + u * p0**2 + v * p0**3 + w * p0**4 + s * p0**5 + t * p0**6
    H = [1]
    for i in range(1, 16):
        H.append(
            -sp.expand(sum(B0.coeff(p0, j) * H[i - j] for j in range(2, min(i + 1, 7))))
        )
    log15 = sp.expand(sum(j * B0.coeff(p0, j) * H[15 - j] for j in range(2, 7))) / 15
    U, R = H[11], H[13]
    f = (
        -i0 * (H[15] + 3 * v * H[12])
        + m * (8 * log15 + 3 * H[15] + v * H[12])
        + d * R
        + e * U
    )
    prim = [U, R] + [f.diff(ii) for ii in even]
    for i, ind in zip([0, 2, 3, 5, 6], even):
        top, fx = head(ff[i], [2, 3, 4, 5, 6, 2, 4, 2, 0])
        assert top == 15 - [6, 5, 4, 3, 2][even.index(ind)]
        assert sp.expand(fx - f.diff(ind).subs(i0, 1)) == 0
    for i, ref, n in [(1, U, 11), (4, R, 13)]:
        top, fx = head(ff[i], [2, 3, 4, 5, 6, 2, 4, 2, 0])
        assert top == n and sp.expand(fx - ref) == 0
    assert (
        head(ff[7], [4, 6, 8, 10, 12, 4, 8, 5, 0])[1]
        == -20 * a**2 + 6 * v * d - 12 * v * m * u - 12 * v * u
    )
    for nm, vs in [("v", {v: 1}), ("s", {v: 0, s: 1})]:
        for nm2, ch in [
            ("i", {i0: 1}),
            ("f", {i0: 0, m: 1}),
            ("d", {i0: 0, m: 0, d: 1}),
            ("e", {i0: 0, m: 0, d: 0, e: 1}),
        ]:
            sub0 = vs | ch
            pow0 = []
            if nm2 == "i":
                if nm == "v":
                    sub0[d] = 2 * (m + 1) * u
                    pow0 = [m + 5, u**3, s**12, w**2, e**2]
                else:
                    pow0 = [m - 3, u**4, d**4, t**2, w**2, e**2]
            if nm + nm2 == "vd":
                pow0 = [u, w, s, 3 * t - 2, e]
            unit(
                "first " + nm + nm2,
                [p.subs(sub0, simultaneous=True) for p in prim],
                [v0 for v0 in (e, d, t, s, w, u, m) if v0 not in sub0],
                powers=pow0,
            )
    assert (
        sp.gcd(
            6 - 20 * a**2, -480 * a**4 - 564 * a**3 - 240 * a**2 - 36 * a, modulus=prime
        )
        == 1
    )
    assert (
        head(M3, [2, 3, 4, 5, 6, 3, 5, 3, 1])[1].subs({v: 1, d: 1})
        == -480 * a**4 - 564 * a**3 - 240 * a**2 - 36 * a
    )


if __name__ == "__main__":
    first()
    initial_cases()
