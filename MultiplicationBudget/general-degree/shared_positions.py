import json
from pathlib import Path

from flint import arb, ctx
from flint import arb_mat as Mat

from onespectrum import count, evaluate
from weak_wall import model, norm, verify


def markcheck(raw):
    assert len(raw) == 44 and raw[43] == 10**15
    z = [(arb(t) / 10**15).mid() for t in raw]
    for _ in range(8):
        f, D = evaluate(z)
        dz = D.solve(f).entries()
        z = [(v - t).mid() for v, t in zip(z[:43], dz, strict=True)] + [z[43]]
    f, D = evaluate(z)
    box = [v + arb(0, arb(2) ** -280) for v in z[:43]] + [z[43]]
    B = D.inv().mid()
    _, J = evaluate(box)
    check(B, J, f, 280)
    n, _, h = count(box)
    assert n == 2 and h < 0
    return box


def check(B, J, f, log):
    I = Mat([[int(i == j) for i in range(43)] for j in range(43)])
    assert (
        norm(B * f) < arb(2) ** (-log - 4)
        and norm(B) < arb(2) ** 25
        and norm(I - B * J) < arb(1) / 4
    )


def weakcheck(raw, head):
    z = [v.mid() for v in head] + [(arb(t) / 10**15).mid() for t in raw[2:]]
    for _ in range(8):
        f, J = model(z)
        dp = J.solve(f).entries()
        z = z[:2] + [(v - t).mid() for v, t in zip(z[2:], dp, strict=True)]
    B = model(z)[1].inv().mid()
    x = head + [t + arb(0, arb(2) ** -180) for t in z[2:]]
    f = model(head + z[2:])[0]
    _, J = model(x)
    check(B, J, f, 180)
    h = x[2] - x[0] * x[7] - x[1] * x[6] + 2 * x[6] * x[7]
    assert h < 0
    return x, verify(x)


def run():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 650
    data = json.loads(Path(__file__).with_name("shared-positions.json").read_text())
    assert len(data) == 11
    A = markcheck(data[-1])
    hs = [A[3]]
    print("one true position, two correctable", A[1].str(8), A[2].str(8), A[3].str(8))
    for k, raw in enumerate(data[:10]):
        z, (r, t) = weakcheck(raw, A[1:3])
        assert k == t and all(0 not in z[3] - w for w in hs)
        hs.append(z[3])
        print(
            "no true position, correctable",
            k,
            "real",
            r,
            "octics differ at row 4",
            z[3].str(8),
        )
    print("PASS")


if __name__ == "__main__":
    run()
