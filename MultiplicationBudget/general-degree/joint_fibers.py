"""Dyadic proof for a common readout of the three real extensions.

All constants have their exact indicated grid values. No floating point
arithmetic. Use assertions. See JOINT-FIBERS.md for the proof.
"""

import json
from pathlib import Path

import eight_cubic
import seven_cubic
from dyadic_chart import J0, J1, UNIT, Box, Jet, Poly, linear, refine, verify
from joint_cubic import invertible, lower_eight
from seven_cubic import polar_pair, power

if not __debug__:
    raise RuntimeError("enable assertions")

SEEDS = json.loads(Path(__file__).with_name("joint_fibers.json").read_text())
X, S, Q, I = [power(i) for i in (1, 2, 4, 0)]


def values(items):
    return [Jet(t, {}) for t in items]


def boxes(items, exp):
    return [Box(t, UNIT >> exp) for t in items]


def integers(key):
    return [a * (UNIT >> 46) for a in SEEDS[key]]


def exact(z, val=0):
    return z.v.bound() == 0 if val == 0 else z.v.c == val * UNIT and z.v.r == 0


def monic(f, n):
    assert len(f.c) == n + 1 and exact(f[n], 1) and not f[n].d
    assert exact(f[n - 1]) and not f[n - 1].d


def read(f, vs):
    """Coordinates in an ordered monic echelon system, at the pivot rows."""
    out = []
    p = f
    for g in vs:
        assert exact(g.c[-1], 1)
        c = p[len(g.c) - 1]
        out.append(c)
        p = p - g * c
    for a in p.c:
        assert abs(a.v.c) <= a.v.r  # auxiliary consistency check
    return out


def quo(y, d):
    """Monic long division, dropping each pivot without interval cancellation."""
    assert exact(d.c[-1], 1)
    v = y.c[:]
    k = len(d.c) - 1
    out = [J0] * (len(v) - k)
    for i in reversed(range(len(out))):
        a = v[i + k]
        out[i] = a
        for j in range(k):
            v[i + j] = v[i + j] - a * d[j]
    return Poly(out)


def six(z, l):
    """The three six-product charts and one further product by a twelve."""
    L = Q + S * z[0] + X * z[1]
    H = power(8) + linear(z[2:8], [power(i) for i in (6, 5, 4, 3, 2, 1)])
    T = H * L
    V = [T, H, Q, S, X, I]
    M = T + linear(z[8:12], V[1:5])
    if l == 0:
        P = M * (Q + S * z[12] + X * z[13])
        Z = (P + linear(z[14:20], V)) * (P + linear(z[20:25], V[:-1]))
    elif l == 1:
        P = M * (H + linear(z[12:15], V[2:5]))
        Z = (P + linear(z[15:20], V[:-1])) * (T + linear(z[20:25], V[1:]))
    else:
        N = linear(z[15:19], V[1:5])
        P = (M - N) * (M + N)
        Z = (P + linear(z[20:25], V[:-1])) * (H + linear(z[12:15], V[2:5]) + I * z[19])
    Z = Z + linear(z[25:31], V)
    monic(Z, 32)
    if len(z) == 31:
        return Z
    D = T + linear(z[31:36], V[1:])
    Y = D * Z + linear(z[36:42], [P] + V[1:])
    monic(D, 12)
    monic(Y, 44)
    return Y, Z, D, V


def make_six(l, p=None):
    def chart(z):
        y = six(z, l)
        if p is not None:
            y = y - p
        return Poly(y.c[:31] + [J1])

    return type("Six", (), {"chart": staticmethod(chart)})


def seven(z):
    T, V, A, B = polar_pair(z)
    W = [T] + V + [I]
    Y = (A + B * z[24] + linear(z[25:31], W)) * (B + linear(z[31:37], W)) + linear(
        z[37:43], W
    )
    monic(Y, 44)
    return Y, [A, B, T, V[0]], W


def shift(z, y, coefs):
    a, b, _, _ = coefs
    t = z[:]
    t[30] = z[30] + b - a * z[24]
    t[36] = z[36] + a
    t[37:] = [J0] * 6
    base, _, V = seven(t)
    return t[:37] + read(y - base, V)


def starting(k):
    model = seven_cubic if k == 7 else eight_cubic
    center = refine(model.chart, [v * UNIT // 10**17 for v in model.SEED], 5)
    verify(model.chart, center, 174, 15, 184, 3)
    z = values(boxes(center, 174))
    assert z[23].v.c - z[23].v.r > UNIT // 8
    if k == 7:
        return z
    T, V, _, _ = polar_pair(z)
    D = T + linear(z[42:46], V[::-1]) + I * z[53]
    monic(D, 12)
    y = quo(power(56) + power(3), D)
    monic(y, 44)
    t = lower_eight(z)
    y1, _, W = seven(t)
    return t[:37] + [a + b for a, b in zip(t[37:], read(y - y1, W), strict=True)]


def compare(k):
    print("upper budget", k)
    z = starting(k)
    y0, aux, _ = seven(z)
    invertible(seven_cubic, [w.v for w in z])
    pro = integers("solk" + str(k))
    alpha = Jet(Box(pro[126]), {})

    def joint(w):
        target = y0 + linear([alpha] + w[126:], aux)
        v = []
        for i in range(3):
            a = six(w[42 * i : 42 * i + 42], i)[0]
            v.extend((a - target).c[:43])
        assert len(v) == 129
        return Poly(v + [J1])

    proposal = pro[:126] + pro[127:]
    mid = refine(joint, proposal, 4)
    verify(joint, mid, 112, 24, 121, 5)
    bind = boxes(mid, 112)
    u = values(bind)
    coeffs = [alpha] + u[126:]
    target = y0 + linear(coeffs, aux)
    shifted = shift(z, target, coeffs)
    invertible(seven_cubic, [v.v for v in shifted])
    print("readout transversality at 5,6,7")

    def slices(w):
        delta = linear(w[126:], [power(i) for i in (5, 6, 7)])
        v = []
        for i in range(3):
            a = six(w[42 * i : 42 * i + 42], i)[0]
            v.extend((a - delta).c[:43])
        return Poly(v + [J1])

    chart = type("Slices", (), {"chart": staticmethod(slices)})
    invertible(chart, bind[:126] + [Box(0)] * 3)
    ds = []
    for i in range(3):
        print("lower", "ABC"[i])
        a = u[42 * i : 42 * i + 42]
        _, Z, D, V = six(a, i)
        h = a[5] - a[2] * a[1] - a[3] * a[0] + (a[0] * a[1] + a[0] * a[1])
        assert abs(h.v.c) - h.v.r > UNIT // 64
        d = D[10].v
        for di in ds:
            assert abs(d.c - di.c) > d.r + di.r + UNIT // 1024
        ds.append(d)
        corr = read(quo(target, D) - Z, V)
        fixed = a[:25] + [r + b for r, b in zip(a[25:31], corr, strict=True)]
        invertible(make_six(i), [v.v for v in fixed])
        # The unshifted quotient generally has its own four-product prefix.
        other = quo(y0, D)
        monic(other, 32)
        f = make_six(i, other).chart
        center = refine(f, integers(f"kalt{k}{i}"), 5)
        verify(f, center, 66, 27, 71, 4)
        assert abs(center[2] - a[2].v.c) > a[2].v.r + (UNIT >> 66) + (UNIT >> 20)
    print("PASS", k, "three readouts and six real quotient inverses")


if __name__ == "__main__":
    compare(7)
    compare(8)
