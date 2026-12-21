"""Generic fold tests at infinite octic readout on both walls."""

from collision_walls import escape_numerator
from inverse_jet import (
    P,
    X,
    at,
    data,
    det,
    diff,
    dot,
    interp,
    inv,
    inverse,
    lin,
    newpoint,
    plus,
    scale,
    transpose,
)

if not __debug__:
    raise RuntimeError("enable assertions")


def run(escape):
    z = newpoint(43)
    z[23] = z[38] = 0
    chart = escape_numerator if escape else data
    lam = 2 * z[22] % P if escape else 1
    lag = interp(13)
    u, v = z[2:4]
    assert u * v

    def values(x):
        t = 2 * x[22] % P if escape else 1
        f = chart(x)[0][:-2]
        d, e, u, v = x[:4]
        w = x[5]
        g = f[:]
        g[3] = (
            f[3]
            - (v - e) * f[6]
            - (u - d) * f[5]
            + (u * (v - e) + v * (u - d) - w) * f[8]
        ) % P
        g[5], g[6], g[8] = t * v % P, t * u % P, t * x[38] % P
        return g, f

    def series(z, v):
        samples = [values(plus(z, scale(i, v))) for i in range(14)]
        ds = 2 * (v + [0] * 43)[22] % P if escape else 0

        def one(i):
            num = [lin(row, [sample[i] for sample in samples]) for row in lag[:3]]
            f = scale(inv(lam), num[0])
            a = scale(inv(lam), diff(num[1], scale(ds, f)))
            b = scale(inv(lam), diff(num[2], scale(ds, a)))
            return a, b

        return one(0), one(1)

    def jac(t):
        z[37] = t
        return transpose([series(z, X(i))[0][0] for i in range(43)])

    c = det(jac(0))
    m = (det(jac(1)) - c) % P
    assert m and det(jac(7)) == (c + 7 * m) % P
    root = -c * inv(m) % P
    J = jac(root)
    assert det(J) == 0
    M = inverse([r if i != 3 else X(23) + [0] * 19 for i, r in enumerate(J)])
    n = at(M, X(3))
    assert n[23] == 1 and n[2] == n[3] == n[38] == 0
    assert at(J, n) == [0] * 43
    k = [
        (int(i == 3) - sum(a * b for a, b in zip(J[3], col, strict=True))) % P
        for i, col in enumerate(transpose(M))
    ]
    assert k[3] == 1 and not any(dot(k, col) for col in transpose(J))
    (_, half), (direction, _) = series(z, n)
    fold = dot(k, half)
    separate = (-2 * u * direction[5] + 3 * v * direction[6] - u * v * direction[8]) % P
    print("X escape" if escape else "collision")
    print(
        "linear", c, m, "root", root, "fold", fold, "fourth", n[4], "prefix", separate
    )
    assert fold * n[4] * separate


if __name__ == "__main__":
    run(False)
    run(True)
    print("PASS")
