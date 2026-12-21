"""Check that a whole readout plane on each wall has only finitely many bad critical points."""

from collision_walls import escape_numerator
from inverse_jet import (
    P,
    X,
    at,
    data,
    det,
    diff,
    dot,
    gcd,
    interp,
    inv,
    inverse,
    lin,
    newpoint,
    plus,
    scale,
    transpose,
    trim,
)

if not __debug__:
    raise RuntimeError("enable assertions")


def run(escape):
    origin = newpoint(43)
    origin[23] = 0
    chart = escape_numerator if escape else data
    lam = 2 * origin[22] % P if escape else 1
    lag = interp(11)

    def series(z, v):
        slots = [chart(plus(z, scale(i, v)))[0][:-2] for i in range(12)]
        num = [lin(row, slots) for row in lag[:3]]
        ds = 2 * (v + [0] * 43)[22] % P if escape else 0
        f = scale(inv(lam), num[0])
        a = scale(inv(lam), diff(num[1], scale(ds, f)))
        b = scale(inv(lam), diff(num[2], scale(ds, a)))
        return a, b

    def shift(t):
        return plus(origin, scale(t, X(37)))

    def jac(t):
        z = shift(t)
        return transpose([series(z, X(i))[0] for i in range(43)])

    J = jac(0)
    D = [diff(s, t) for s, t in zip(jac(1), J, strict=True)]
    assert jac(7) == [plus(s, scale(7, t)) for s, t in zip(J, D, strict=True)]
    delta, ns, ks = [], [], []
    for i in range(9):
        M = [plus(s, scale(i, t)) for s, t in zip(J, D, strict=True)]
        d = det(M)
        assert d
        adj = [scale(d, r) for r in inverse(M)]
        delta.append(d)
        ns.append([r[3] for r in adj])
        ks.append(adj[23])
    T = interp(8)
    f = trim(at(T, delta))
    assert len(f) == 6
    g = [i * t % P for i, t in enumerate(f)][1:]
    h = trim(at(T, [r[23] for r in ns]))
    assert h == trim(at(T, [r[3] for r in ks]))
    n = [lin(row, ns) for row in T]
    k = [lin(row, ks) for row in T]

    def value(i):
        v = [pow(i, j, P) for j in range(9)]
        a, b = lin(v, n), lin(v, k)
        return dot(b, series(shift(i), a)[1])

    B = trim(at(interp(25), [value(i) for i in range(26)]))
    u, v = origin[2:4]
    sep = trim([(2 * u * r[3] - 3 * v * r[2]) % P for r in n])
    assert u * v and gcd(f, g) == gcd(f, h) == gcd(f, B) == gcd(f, sep) == [1]
    print("separation", sep)
    print("X escape" if escape else "collision")
    print("det", f, "adjoint guard", h)
    print("fold coefficient", B)
    print("all four gcds are one")


if __name__ == "__main__":
    for escape in [False, True]:
        run(escape)
    print("PASS")
