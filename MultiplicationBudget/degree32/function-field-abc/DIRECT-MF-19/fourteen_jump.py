"""Check the orientation of the two real ends in FOURTEEN-JUMP.md."""

from functools import cache

import fourteen as base

if not __debug__:
    raise RuntimeError("Use assertions.")


def det(rows):
    @cache
    def minor(cols):
        if not cols:
            return base.one
        row = rows[len(rows) - len(cols)]
        return sum(
            (
                (-1) ** k * row[j] * minor(cols[:k] + cols[k + 1 :])
                for k, j in enumerate(cols)
                if row[j]
            ),
            base.zero,
        )

    return minor(tuple(range(len(rows))))


def check():
    u, v = base.u, base.v
    scaled, k = base.scaled()
    raw, unscaled_k = base.equations()
    # In raw, U,W,L,G are S0 u/K,w/K,ell/K,g/K^2, respectively.
    weights = (8, 6, 7, 4, 8, 3, 2, *range(16, 1, -1), *range(21, 8, -1))
    assert len(weights) == 35
    row_weights = (13, 14, 15, 17, 25, 25, 27, 28)
    for f, weight in zip([*raw, unscaled_k], (*row_weights, 9), strict=True):
        assert all(
            sum(d * w for d, w in zip(mon, weights)) == weight for mon in f.monoms()
        )
    # W E6 - U E7 = h E5.
    assert not ((base.W * raw[6] - base.U * raw[7]) % raw[5])
    poles = (0, 1, 1, 1, 2, 2, 2, 2)
    orders = (4, 3, 1, 3, 3, 3, 5, 3)
    selected = (0, 1, 2, 3, 4, 5, 7)
    rows = []
    for i in selected:
        assert min(m[35] for m in scaled[i].monoms()) == orders[i]
        rows.append(base.jet(scaled[i], orders[i]))
    assert sum(row_weights[i] + poles[i] - orders[i] for i in selected) == 126
    assert sum(poles[i] for i in selected) == 9
    # Jacobian in row order 0,1,2,3,4,5,7 and column order W,U,r3,u,v,A,D.
    cols = (2, 1, 41, 36, 37, 38, 39)
    jac = det([[z.derivative(i) for i in cols] for z in rows])
    center = {
        2: -v / 2,
        1: 5 * v * v * (2 * u - v) / 12,
        21: 40 * u * u + 116 * u * v - 57 * v * v,
        32: 39 * u * u + 685 * u * v / 6 - 667 * v * v / 12,
        38: 10 * u * u + 73 * u * v / 3 - 149 * v * v / 12,
    }
    # Solve the two remaining triangular equations directly.
    assert (
        rows[3].derivative(41) == -base.one and rows[0].derivative(39) == 4 * base.one
    )
    center[41] = base.change(rows[3] + base.r3, center)
    center[39] = base.change(base.D - rows[0] / 4, center)
    assert not any(base.change(row, center) for row in rows)
    leading = base.change(jac, center)
    assert leading == 128 * v**3 * (256 * u**2 - 4 * u * v + 359 * v**2)
    assert base.change(base.jet(k, 3), center) == 8 * center[1]
    print("Limit determinant:", leading)
    print("Physical row multiplier: t^126 v^9")

    # Raw source x as rational functions of z at fixed high data and tau.
    # Theta denotes t^3. pp is tau. The independent last variable is Theta.
    U, W, r3, A, theta, tau = base.U, base.W, base.r3, base.A, base.t, base.pp
    pairs = (
        (theta**3 * tau, 4 + theta * r3),
        (U, theta),
        (W, theta**2),
        (u, theta),
        (base.one, theta**3 * v),
        (base.one, theta),
        (A, base.one),
    )
    jac_num = det(
        [
            [n.derivative(i) * d - n * d.derivative(i) for i in (*cols[:-1], 35)]
            for n, d in pairs
        ]
    )
    # det(dx/dz) = -tau/(theta^5 r^2 v^2).
    assert jac_num == -tau * theta**11
    print("Raw coordinate determinant: -tau / (theta^5 r^2 v^2)")


if __name__ == "__main__":
    check()
