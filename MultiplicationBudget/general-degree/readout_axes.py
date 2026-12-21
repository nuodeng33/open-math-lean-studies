"""Regular axis fibers supplying the complex directions. Run with Python and python-flint."""

from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

import eight_cubic
import seven_cubic
from dyadic_chart import UNIT, refine, verify

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 256
X = arb_poly([0, 1])
tags = [3] + list(range(5, 31))
flagdir = Path(__file__).resolve().parent.parent / "degree32" / "function-field-abc"


def actual(z, tag):
    if tag == "A":
        u, v, w, d, e, c6, c5, c3, a, b, omega, alpha, *others = z
        H = X**8 + u * X**6 + v * X**5 + w * X**3
        T = (
            X**12
            + d * X**10
            + e * X**9
            + (w + u * e + v * d - 2 * u * v) * X**7
            + c6 * X**6
            + c5 * X**5
            + c3 * X**3
        )
        M = (T + omega * H) * (X**4 + a * X**2 + b * X) + alpha * T
        M += sum(
            g * X**j for g, j in zip(others[:8], [8, 6, 5, 4, 3, 2, 1, 0], strict=True)
        )
        q, j, n4, n2, n1, r, s = others[8:]
        N = q * T + j * H + n4 * X**4 + n2 * X**2 + n1 * X
        return (M + N) * (M - N) + r * T + s * H - X**16
    u, v, c4, w, c2, c1, c0, d, e = z[:9]
    H = X**8 + u * X**6 + v * X**5 + c4 * X**4 + w * X**3 + c2 * X**2 + c1 * X + c0
    M = X**12 + d * X**10 + e * X**9 + (w + u * e + v * d - 2 * u * v) * X**7
    M += sum(g * X**j for g, j in zip(z[9:17], [8, 6, 5, 4, 3, 2, 1, 0], strict=True))
    U = z[17] * H + z[18] * X**4 + z[19] * X**2 + z[20] * X
    V = z[22] * X**4 + z[23] * X**2 + z[24] * X + z[25]
    if tag == "B":
        return (H * (M - U - z[21]) + V) * (M + U + z[21]) + z[26] * H - X**3
    assert tag == "C"
    return H * ((M + U) * (M - U) + z[21] * H + V) + z[26] * M - X**3


def testaxis(tag, seed, scale):
    def ev(x):
        z = [arb_poly([t]) for t in x]
        y = actual(z, tag)
        cols = []
        for i in range(27):
            a = z.copy()
            a[i] += X**64
            f = actual(a, tag)
            cols.append([f[64 + j] for j in tags])
        return arb_mat([[y[j]] for j in tags]), arb_mat(cols).transpose()

    x = [arb(str(a)) / scale for a in seed]
    for _ in range(4):
        y, J = ev(x)
        x = [(a - d).mid() for a, d in zip(x, J.solve(y).entries(), strict=True)]
    y, J = ev(x)
    B = arb_mat([[v.mid() for v in row] for row in J.inv().tolist()])
    rad = arb(2) ** -92
    z = [a + arb(0, rad) for a in x]
    _, J = ev(z)
    I = arb_mat([[int(i == j) for j in range(27)] for i in range(27)])
    assert all(sum(abs(a) for a in row) < arb(1) / 4 for row in (I - B * J).tolist())
    assert all(abs(a) < rad / 4 for a in (B * y).entries())
    u, v = z[:2]
    w = z[2 if tag == "A" else 3]
    d, e = z[3:5] if tag == "A" else z[7:9]
    guards = [u, v, w, w - u * (e - v) - v * (d - u) + 2 * (d - u) * (e - v)]
    if tag == "A":
        a, b = z[8:10]
        guards += [w - u * b - v * a + 2 * a * b, b, z[20]]
    else:
        guards.append(z[17])
    assert all(0 not in a for a in guards)
    print(tag, "nonzero entries, ratio w/(uv)", (w / (u * v)).str(9))
    return w / (u * v)


def main():
    s = (flagdir / "J14" / "verify-j14-a-two-cones.py").read_text()
    seeds = [
        list(map(int, line.split("([1,")[1].split("]")[0].split(",")))
        for line in s.splitlines()
        if line.lstrip().startswith("([1,")
    ]
    a, b = [testaxis("A", row, 10**14) for row in seeds[:2]]
    assert 0 not in (a - b)
    rows = (flagdir / "J15" / "axis-seeds.txt").read_text().splitlines()
    for tag in ("B", "C"):
        (row,) = [line.split()[2:] for line in rows if line.startswith(tag + " 3 ")]
        testaxis(tag, row, 10**11)
    for mod, exp, gain in [(seven_cubic, 28, 10), (eight_cubic, 32, 9)]:
        z = refine(mod.chart, [a * UNIT // 10**17 for a in mod.SEED], 3)
        verify(mod.chart, z, exp, gain, 150, 2)
        assert all(abs(z[j]) > UNIT // 100 for j in (2, 3, 5)) and z[23] > UNIT // 10
        print(len(z) + 1, "absolute values of u,v,w > 1/128 and spacing positive")


if __name__ == "__main__":
    main()
