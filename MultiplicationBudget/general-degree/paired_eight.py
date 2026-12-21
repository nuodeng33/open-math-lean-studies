"""Uniform negative quadratic in two further directions at degree 56.

Uses both exact interval derivative codes from the same directory.
"""

import io
from contextlib import redirect_stdout

import paired_jet as p
import paired_rho as alt


def main():
    b, c, starts = p.skeleton()
    x = p.x
    old_d = p.D
    p.A = p.A + 6 * x
    p.H = alt.H = p.R**2 + p.A
    p.D, p.E = divmod(p.A**2, p.R)
    sigma = lambda f: f[3] + f[6] - 2 * f[4] - 2 * f[5]
    assert sigma(p.E) == -47
    b = b + (p.D - old_d) * p.r
    c = c - 24000 * x - 16 * x**3
    assert sigma((p.A * p.D) // p.R) == -2
    assert sigma((p.A * p.Q) // p.R) == 1
    assert sigma((p.A * x) % p.R) == -4
    assert sigma((p.A * x**2) % p.R) == 5

    def evaluate(v, w):
        C = c + v * p.Q + w * p.D
        D3 = -42 * w * x**3
        base = x**56 + 4 * p.A * x**42 + 4 * b * x**35 + 4 * C * x**28 + 4 * D3 * x**21
        with redirect_stdout(io.StringIO()):
            first = [p.jet(b, C, z, D3) for z in starts]
            second = [alt.audit(z, base) for z in starts]
        for ans in [first, second]:
            assert 3 < 1000 * p.M([t[1] for t in ans]).det() < 4
        return tuple(ans[0][0] - ans[1][0] for ans in [first, second])

    table = [
        evaluate(*pair) for pair in [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    ]
    for o, q, d, qq, qd, dd in zip(*table):
        # a v^2 + 2 h v w + e w^2 + f v + g w + o
        a = (qq - 2 * q + o) / 2
        e = (dd - 2 * d + o) / 2
        h = (qd - q - d + o) / 2
        f = q - a - o
        g = d - e - o
        det = a * e - h * h
        assert -70 < 1000 * a < -69 and 19 < 10000 * det < 20
        top = o - (f * f * e + g * g * a - 2 * f * g * h) / (4 * det)
        assert -590 < top < -589
        print("a", a.str(14), "det", det.str(14), "maximum", top.str(14))
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
