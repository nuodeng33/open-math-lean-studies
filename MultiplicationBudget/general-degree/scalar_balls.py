"""Certified real tails for the corrected six- and seven-product programs."""

from itertools import product
from pathlib import Path

from flint import arb, arb_mat, ctx

from scalar_67 import relaxed


def norm(A):
    return max(
        sum(abs(A[i, j]) for j in range(A.ncols())).upper() for i in range(A.nrows())
    )


def certify(c, l, rho, x):
    eps = arb(2) ** -110
    den = 10**39 if c == "A" else 10**15
    r = 44 if c in "DE" else 32
    assert len(x) == r and x[0] == l * den
    z = [arb(l)] + [(arb(i) / den).mid() for i in x[1:]]
    for _ in range(7):
        b, D, _ = relaxed(c, z, balls=True)
        delta = D.solve(b).entries()
        z = [arb(l)] + [(a - b).mid() for a, b in zip(z[1:], delta, strict=True)]
    b, D, weights = relaxed(c, z, balls=True)
    B = arb_mat(r - 1, r - 1, [t.mid() for t in D.inv().entries()])
    assert norm(B) < 2**52
    assert norm(B * b) < arb(2) ** -220
    box = [arb(l)] + [a + arb(0, eps) for a in z[1:]]
    _, Dbox, _ = relaxed(c, box, balls=True)
    Id = arb_mat([[int(i == j) for j in range(r - 1)] for i in range(r - 1)])
    assert norm(Id - B * Dbox) < arb(1) / 4
    u, v, s = box[:3]
    d, e = box[6:8]
    h = s - u * e - v * d + 2 * d * e
    tau = box[14]
    assert tau > arb(2) ** -20
    if c == "A":
        assert abs(box[27]) > arb(2) ** -9
    else:
        assert rho * v > arb(2) ** -8
    assert rho * l * h > arb(2) ** -6
    if r == 44:
        assert box[30] > 0
    assert weights[14] == (7 if c == "A" else 11 if c in "BE" else 15)
    # Ordinary fixed-tau linearization on the whole contracting box.
    _, T, _ = relaxed(c, box, "T", balls=True)
    det = Dbox.det()
    # Cofactors for e_0 and e_14 have the same sign convention.
    tangent = T.det() / det
    assert tangent * tau * l > 0
    print(c, l, rho, "tau", tau.str(7), "res", h.str(7), "slope", tangent.str(7))


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 420
    seen = set()
    for line in (
        Path(__file__)
        .with_name("scalar-seeds.txt")
        .read_text(encoding="ascii")
        .splitlines()
    ):
        k, l, rho, *z = line.split()
        tag = (k, int(l), int(rho))
        assert tag not in seen
        seen.add(tag)
        certify(*tag, list(map(int, z)))
    assert seen == set(product("ABCDE", (-1, 1), (-1, 1)))
    print(
        "20 regular seeds. Box radius 2^-110. Inverse < 2^52. Contraction < 1/4. Error < 2^-220."
    )
    print("PASS")


if __name__ == "__main__":
    main()
