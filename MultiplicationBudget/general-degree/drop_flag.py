"""Low Taylor determinants at the uncentered degree-drop programs."""

import ast
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

import odd_six_arb as six
from seven_cubic_reverse import evaluate as upper

if not __debug__:
    raise RuntimeError("assertions required")
ctx.prec = 320
g = Path(six.__file__).resolve().parent


def prefixes(tag, z, X):
    def block(i, cols):
        return sum(v * C for v, C in zip(z[i:], cols))

    def powers(i, ds):
        return block(i, [X**d for d in ds])

    O, S, Q = X**0, X**2, X**4
    if tag in ("44", "56"):
        L = Q + powers(0, (2, 1))
        H = X**8 + powers(2, (6, 5, 4, 3, 2, 1))
        T = H * L
        old = [H, Q, S, X]
        M = T + block(8, old)
        R = H + block(12, old[1:])
        N = block(15, old)
        K = block(19, old)
        A = M**2 - N**2 + z[23] * (R**2 - K**2)
        B = M * R - N * K
        W = [O, X, S, Q, H, T, B, A]
        if tag == "56":
            W.append((A + block(24, W[1:7])) * (B + block(30, W[1:6])))
        t = z[23].sqrt()
        W[6], W[7] = A + 2 * t * B, A - 2 * t * B
        return W
    if tag == "A":
        a, b, w, d, f = z[:5]
        H = X**8 + powers(0, (6, 5, 3))
        T = X**12 + powers(3, (10, 9, 6, 5, 3))
    else:
        a, b, w, d, f = z[0], z[1], z[3], z[7], z[8]
        H = X**8 + powers(0, (6, 5, 4, 3, 2, 1, 0))
        T = X**12 + powers(7, (10, 9, 8, 6, 5, 4, 3, 2, 1, 0))
    T += (w + a * (f - b) + b * (d - a)) * X**7
    if tag == "A":
        V = (
            (T + z[10] * H) * (Q + powers(8, (2, 1)))
            + z[11] * T
            + powers(12, (8, 6, 5, 4, 3, 2, 1, 0))
        )
    else:
        U = z[17] * H + powers(18, (4, 2, 1))
        V = H * (T - U) if tag == "B" else T**2 - U**2
    return [O, X, S, Q, H, T, V]


def check(tag, raw, axis_sign=None):
    n = 32 if tag in ("A", "B", "C") else int(tag)
    alpha = arb(1) if n == 32 else arb(3) / 2
    slots = six.slots if n == 32 else list(range(n - 1))
    a = alpha / n
    L = arb_poly([-a, 1])
    target = L**n + alpha * L ** (n - 1)
    if axis_sign is not None:
        assert axis_sign in (-1, 1)
        a = arb(0)
        X = arb_poly([0, 1])
        target = X**n + axis_sign * X ** (n - 2)

    def values(x):
        if n == 32:
            y, _, J, b = six.evaluate(tag, x, 1)
            y[slots.index(29), 0] = b
            y[slots.index(27), 0] += 1
        else:
            y, J = upper(x)
            y[3, 0] += 1
        for i, j in enumerate(slots):
            y[i, 0] -= target[j]
        return y, J

    x = [arb(q) / (10**11 if n == 32 else 10**17) for q in raw]
    for _ in range(5):
        y, J = values(x)
        x = [(v - b).mid() for v, b in zip(x, J.solve(y).entries(), strict=True)]
    y, J = values(x)
    P = J.inv().mid()
    eye = arb_mat([[int(i == j) for i in slots] for j in slots])
    r = arb(2) ** -100
    box = [v + arb(0, r) for v in x]
    _, J = values(box)
    assert all(abs(v) < r / 4 for v in (P * y).entries())
    assert all(sum(map(abs, row)) < arb(1) / 4 for row in (eye - P * J).tolist())
    if n == 32:
        assert all(0 not in v for v in six.guards(tag, box))
    else:
        assert box[23] > 0
    W = prefixes(tag, box, arb_poly([a, 1]))
    assert len(W) == {32: 7, 44: 8, 56: 9}[n]
    for k in range(3 if axis_sign is None else 5, len(W) + 1):
        det = arb_mat([[p[j] for p in W[:k]] for j in range(k)]).det()
        print(tag, "face" if axis_sign is None else axis_sign, k, det.str(10))
        assert abs(det) > arb(2) ** -32


if __name__ == "__main__":
    script = (
        g.parent / "degree32" / "function-field-abc" / "J16" / "verify-j16-degree31.py"
    )
    rows = ast.literal_eval(
        script.read_text(encoding="utf8")
        .split("seeds=", 1)[1]
        .split("for key in 'ABC'", 1)[0]
    )
    for tag in "ABC":
        check(tag, rows[tag])
    checked = []
    for line in (g / "boundary-axes-seeds.txt").read_text().splitlines():
        tag, *r = line.split()
        check(tag, list(map(int, r)))
        checked.append(tag)
    assert checked == ["44", "56"]
    from axes_full import records

    tab = script.parent.parent / "J15" / "axis-seeds.txt"
    signs = []
    for line in tab.read_text(encoding="ascii").splitlines():
        tag, i, *raw = line.split()
        if abs(int(i)) == 30:
            sign = int(i) // 30
            check(tag, list(map(int, raw)), sign)
            signs.append((tag, sign))
    assert sorted(signs) == [(tag, sign) for tag in "ABC" for sign in (-1, 1)]
    for n in [44, 56]:
        for sign in [-1, 1]:
            check(str(n), records(n)[n - 2, sign], sign)
    print("PASS: all previous spaces at the face and the two adjacent axes.")
