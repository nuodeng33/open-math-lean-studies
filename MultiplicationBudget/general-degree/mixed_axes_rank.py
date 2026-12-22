"""First-order separation at every even axis of the mixed plane tests."""

from pathlib import Path

from flint import arb, arb_mat, ctx

import odd_six_arb as six
from axes_full import records
from seven_cubic_reverse import evaluate as upper

if not __debug__:
    raise RuntimeError("assertions required")
ctx.prec = 320


def cases():
    path = (
        Path(six.__file__).resolve().parent.parent
        / "degree32"
        / "function-field-abc"
        / "J15"
        / "axis-seeds.txt"
    )
    for line in path.read_text(encoding="ascii").splitlines():
        t, i, *raw = line.split()
        if int(i) % 2 == 0:
            yield t, 32, int(i), list(map(int, raw))
    for n in [44, 56]:
        for (i, s), raw in records(n).items():
            if i % 2 == 0:
                yield str(n), n, i * s, raw


def verify(t, n, i, raw):
    if n == 32:
        coords = (0, 1, 2) if t == "A" else (0, 1, 3)
        slots = six.slots

        def ev(x):
            y, _, J, a = six.evaluate(t, x, 1)
            y[slots.index(29), 0] = a
            y[slots.index(27), 0] += 1
            return y, J
    else:
        coords = (2, 3, 5)
        slots = list(range(n - 1))

        def ev(x):
            y, J = upper(x)
            y[3, 0] += 1
            return y, J

    pos = slots.index(abs(i))
    x = [arb(a) / (10**11 if n == 32 else 10**17) for a in raw]
    for _ in range(6):
        y, J = ev(x)
        y[pos, 0] -= 1 if i > 0 else -1
        x = [(v - d).mid() for v, d in zip(x, J.solve(y).entries(), strict=True)]
    y, J = ev(x)
    y[pos, 0] -= 1 if i > 0 else -1
    P = J.inv().mid()
    R = arb(2) ** -120
    z = [a + arb(0, R) for a in x]
    _, J = ev(z)
    eye = arb_mat([[int(i == j) for i in slots] for j in slots])
    assert all(abs(v) < R / 4 for v in (P * y).entries())
    assert all(sum(map(abs, row)) < 2**32 for row in P.tolist())
    assert R / 4 + 2**32 * arb(2) ** -156 + R / 4 < R
    assert all(sum(abs(v) for v in row) < arb(1) / 4 for row in (eye - P * J).tolist())
    if n == 32:
        assert all(0 not in r for r in six.guards(t, z))
    else:
        assert z[23] > 0
    assert 0 not in z[coords[1]]
    A = J.inv()

    def det(drop):
        beta = slots.index(n - 3)
        j = slots.index(n - drop)
        return arb_mat(
            [
                [w * z[h], A[h, beta], A[h, j]]
                for h, w in zip(coords, (2, 3, 5), strict=True)
            ]
        ).det()

    iH, iB, iW = coords
    ratio = x[iB] / z[iB]
    assert ratio > 0
    # Gradients of h*(Bref/B)^(2/3), chi*(Bref/B)^(5/3).
    rows = []
    for idx, power in ((iH, 2), (iW, 5)):
        alpha = arb(power) / 3
        fac = ratio**alpha
        rows.append(
            [
                fac * (A[idx, l] - alpha * z[idx] * A[iB, l] / z[iB])
                for l in range(len(slots))
            ]
        )
    eye2 = arb_mat([[1, 0], [0, 1]])
    for j in (5, 7):
        pair = arb_mat([[row[slots.index(n - k)] for k in (3, j)] for row in rows])
        C = pair.inv().mid()
        defect = eye2 - C * pair
        assert all(sum(map(abs, row)) < arb(1) / 4 for row in defect.tolist())
        assert all(sum(map(abs, row)) < 2**60 for row in (C * arb_mat(rows)).tolist())
    values = det(5), det(7)
    assert all(abs(v) > arb(2) ** -18 for v in values)
    assert abs(z[iH] ** 3 / z[iB] ** 2) < 2**80
    return values, z[coords[0]] ** 3 / z[coords[1]] ** 2


if __name__ == "__main__":
    tt = {}
    seen = set()
    invariants = []
    for t, n, i, raw in cases():
        try:
            vals, I0 = verify(t, n, i, raw)
        except Exception:
            print("Failed", t, n, i, flush=True)
            raise
        assert 0 < abs(i) < n and i % 2 == 0 and abs(i) >= 6
        assert (t, i) not in seen
        seen.add((t, i))
        tt.setdefault(t, []).append(vals)
        assert all(0 not in I0 - q for q in invariants)
        invariants.append(I0)
    for k, row in tt.items():
        print(
            k, len(row), *[min(abs(a).lower() for a in col).str(6) for col in zip(*row)]
        )

    assert {k: len(v) for k, v in tt.items()} == {
        "A": 26,
        "B": 26,
        "C": 26,
        "44": 38,
        "56": 50,
    }
    print("PASS: 166 distinct invariants and 332 nonsingular derivatives")
