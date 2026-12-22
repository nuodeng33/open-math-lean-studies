"""Additional sign check for ONE-ANGULAR-56.md, beside one_minor_56.py."""

from pathlib import Path

from flint import arb, arb_mat, ctx

from one_minor_56 import D, equations, sign, system
from one_minor_direct import proof

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 384


def verify(line):
    x = [arb(v) for v in line.split()]
    assert len(x) == 12
    for _ in range(6):
        f, J = system(x)
        x = [(v - z).mid() for v, z in zip(x, J.solve(f).entries(), strict=True)]
    f, J = system(x)
    P = arb_mat([[t.mid() for t in row] for row in J.inv().tolist()])
    r = arb(2) ** -108
    box = [t + arb(0, r) for t in x]
    assert all(abs(v) < r / 8 for v in (P * f).entries())
    W = P * system(box)[1]
    assert all(
        sum(abs(v - int(i == j)) for j, v in enumerate(row)) < arb(1) / 8
        for i, row in enumerate(W.tolist())
    )
    _, (a, b), (g, h) = equations([D(v) for v in box], True)
    mu = (g + h) / (g - h)
    chi = sign((g - h) * b)
    rho = box[2]
    print("rho", rho.str(8), "lambda", a.str(8), b.str(8), "mu", mu.str(8))
    if a * b < 0:
        assert abs(mu) > 1
        return -1, chi, sign(rho)
    assert a * b > 0
    return 1, sign(mu * chi - 1), sign(rho)


if __name__ == "__main__":
    rows = []
    for name in ["one-minor-seeds.txt", "one-angular-seeds.txt"]:
        rows += (
            Path(__file__).with_name(name).read_text(encoding="utf-8-sig").splitlines()
        )
    sig = [verify(line) for line in rows]
    assert sig == [proof(line.split(), angular=True) for line in rows]
    print("All signatures reproduced in 23 independent equations")
    for s in [-1, 1]:
        assert (-1, 1, s) in sig
        assert (1, 1, s) in sig and (1, -1, s) in sig
    print(sig)
    print("PASS")
