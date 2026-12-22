"""Direct real interval verification of the degree 32 even-odd limits."""

from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 224
X = arb_poly([0, 1])
slots = [3, *range(5, 31)]
n = len(slots)
identity = arb_mat([[int(i == j) for j in range(n)] for i in range(n)])


def polynomial(tag, z):
    def block(start, indices):
        return sum(z[i] * X**j for i, j in enumerate(indices, start))

    if tag == "A":
        A, B, h, d, f = z[:5]
        C = X**8 + A * X**6 + B * X**5 + h * X**3
        T = (
            X**12
            + d * X**10
            + f * X**9
            + (h + A * f + B * d - 2 * A * B) * X**7
            + block(5, [6, 5, 3])
        )
        M = (
            (T + z[10] * C) * (X**4 + z[8] * X**2 + z[9] * X)
            + z[11] * T
            + block(12, [8, 6, 5, 4, 3, 2, 1, 0])
        )
        N = z[20] * T + z[21] * C + block(22, [4, 2, 1])
        return (M + N) * (M - N) + z[25] * T + z[26] * C
    A, B, h, d, f = z[0], z[1], z[3], z[7], z[8]
    C = X**8 + block(0, [6, 5, 4, 3, 2, 1, 0])
    M = (
        X**12
        + block(7, [10, 9, 8, 6, 5, 4, 3, 2, 1, 0])
        + (h + A * f + B * d - 2 * A * B) * X**7
    )
    U = z[17] * C + block(18, [4, 2, 1])
    a = z[21]
    V = block(22, [4, 2, 1, 0])
    if tag == "B":
        return (C * (M - U - a) + V) * (M + U + a) + z[26] * C
    assert tag == "C"
    return C * ((M + U) * (M - U) + a * C + V) + z[26] * M


def limit(tag, z, offset, tau=0):
    odd = (
        {1, 2, 4, 6, 7, 9, 14, 16, 18, 24}
        if tag == "A"
        else {1, 3, 5, 8, 11, 13, 15, 20, 24}
    )

    # All odd slots are of the form a*t+b*t^3.
    def at(t):
        return polynomial(tag, [v * t if i in odd else v for i, v in enumerate(z)])

    A, B, C = at(0), at(1), at(2)

    def row(j):
        a, b, c = A[j + offset], B[j + offset], C[j + offset]
        if j % 2:
            return (8 * b - c + tau * (c - 2 * b)) / 6
        return a + tau * (16 * b - c - 15 * a + tau * (c - 4 * b + 3 * a)) / 12

    return [row(j) for j in slots]


def evaluate(tag, x, tau=0):
    fixed = 23 if tag == "A" else 19
    z = [arb_poly([v]) for v in x]
    r = limit(tag, z, 0, tau)
    a = r[slots.index(29)]
    r[slots.index(29)] = x[fixed] - 1
    r[slots.index(27)] -= 1
    columns = []
    for j in range(n):
        y = z.copy()
        y[j] += X**40
        columns.append(limit(tag, y, 40, tau))
    J = arb_mat(columns).transpose()
    K = arb_mat(J.tolist())
    for j in range(n):
        K[slots.index(29), j] = int(j == fixed)
    return arb_mat([[v] for v in r]), K, J, a


def guards(tag, z):
    if tag == "A":
        A, B, h, d, f = z[:5]
        a, b, q = z[8], z[9], z[20]
    else:
        A, B, h, d, f = z[0], z[1], z[3], z[7], z[8]
        q = z[17]

    def det(k, l):
        return h - A * l - B * k + 2 * k * l

    return [B, q, det(d - A, f - B)] + ([b, det(a, b)] if tag == "A" else [])


def certify(tag, seed):
    assert len(seed) == n and n == 27
    x = [arb(v) / 10**16 for v in seed]
    for _ in range(5):
        r, J, _, _ = evaluate(tag, x)
        x = [(v - dv).mid() for v, dv in zip(x, J.solve(r).entries(), strict=True)]
    r, J, K, _ = evaluate(tag, x)
    B, C = J.inv().mid(), K.inv().mid()
    radius = arb(2) ** -85
    y = [v + arb(0, radius) for v in x]
    _, J, K, a = evaluate(tag, y)
    assert all(abs(t) < radius / 4 for t in (B * r).entries())
    for D in [identity - B * J, identity - C * K]:
        assert all(sum(abs(v) for v in row) < arb(1) / 4 for row in D.tolist())
    G = guards(tag, y)
    assert all(abs(v) > arb(1) / 20 for v in G)
    assert 1 < abs(a) < 10
    # Both signs of tau are useful for the odd-row reflection.
    r0, eta = arb(2) ** -26, arb(2) ** -43
    tau = arb(0, eta)
    box = [t + arb(0, r0) for t in x]
    vals, _, _, a0 = evaluate(tag, x, tau)
    vals[slots.index(29), 0] = a0 - a
    for i in range(n):
        vals[i, 0] += arb(0, eta)
    _, _, K, _ = evaluate(tag, box, tau)
    assert all(abs(v) < r0 / 4 for v in (C * vals).entries())
    assert all(
        sum(abs(t) for t in row) < arb(1) / 4 for row in (identity - C * K).tolist()
    )
    assert all(abs(v) > arb(1) / 20 for v in guards(tag, box))
    print("Verified regular target box and absolute tau through 2^-43")
    print(tag, "a", a.str(12), "guards", *[v.str(7) for v in G])


if __name__ == "__main__":
    lines = (
        Path(__file__)
        .with_name("odd-six-seeds.txt")
        .read_text(encoding="ascii")
        .splitlines()
    )
    assert [line.split()[0] for line in lines] == list("ABC")
    for line in lines:
        tag, *raw = line.split()
        certify(tag, list(map(int, raw)))
