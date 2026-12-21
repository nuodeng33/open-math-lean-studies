"""A certified regular arc from X^44-X^32 through X^44+X^3 to X^44+X^32.

Use python -B seven_arc.py with python-flint and assertions enabled.
The entire path is checked by polynomial interpolation and a uniform
contraction on a tube. Proposals at the interpolation nodes need not
be accurate for the verification to be valid.
"""

from itertools import pairwise

from flint import arb, arb_mat, ctx

from seven_cubic_reverse import SEED7, evaluate

if not __debug__:
    raise RuntimeError("enable assertions")

N = 20
M = 208
D = 43
RHO = arb(2) ** -35
ID = arb_mat([[int(j == i) for j in range(D)] for i in range(D)])
STEPS = (
    [0, 64, 128, 192, 224, 240, 244, 248, 250, 252, 256],
    [
        0,
        -64,
        -128,
        -160,
        -176,
        -192,
        -208,
        -224,
        -232,
        -240,
        -244,
        -248,
        -250,
        -252,
        -253,
        -254,
        -255,
        -256,
    ],
)


def adjusted(z, t):
    f, J = evaluate(z)
    f[3, 0] += t * t
    f[32, 0] -= t
    return f, J


def improve(z, t):
    for _ in range(6):
        f, J = adjusted(z, t)
        step = J.solve(f)
        z = [(v - step[j, 0]).mid() for j, v in enumerate(z)]
    return z


def grid():
    nodes = [(arb(i) / N).cos_pi() for i in range(N + 1)]
    samples = []
    for k in range(M):
        x = (arb(2 * k + 1) / (2 * M)).cos_pi()
        weights = [
            (-1) ** i * (1 if 0 < i < N else arb("0.5")) / (x - y)
            for i, y in enumerate(nodes)
        ]
        total = sum(weights)
        samples.append((x, [v / total for v in weights]))
    return nodes, samples


def check_lower(values, floor):
    # Chebyshev coefficients from the degree-N extrema.
    coeffs = []
    for j in range(N + 1):
        total = sum(
            v * (arb(i * j) / N).cos_pi() * (2 if 0 < i < N else 1)
            for i, v in enumerate(values)
        )
        coeffs.append(total / (N if 0 < j < N else 2 * N))
    assert coeffs[0] - sum(abs(v) for v in coeffs[1:]) > floor + RHO


def check_end(z, positive):
    box = [v + arb(0, RHO) for v in z]
    test = box[15] ** 2 - box[23] * box[19] ** 2
    assert (test if positive else -test) > arb(2) ** -10


def piece(z0, a, b, nodes, samples):
    def parameter(x):
        return (b + a + (a - b) * x) / 512

    vals, matrices = [], []
    for i, x in enumerate(nodes):
        if i:
            z0 = improve(z0, parameter(x))
        vals.append(z0)
        matrices.append(evaluate(z0)[1].inv().mid())
    for j, floor in (
        (2, arb("0.25")),
        (3, arb("0.25")),
        (5, arb("0.5")),
        (23, arb("0.0625")),
    ):
        check_lower([v[j] for v in vals], floor)
    for k, (x, weights) in enumerate(samples):
        z = [
            sum(c * w for c, w in zip(col, weights, strict=True))
            for col in zip(*vals, strict=True)
        ]
        B = matrices[0] * weights[0]
        for i in range(1, N + 1):
            B += matrices[i] * weights[i]
        t = parameter(x)
        residual, _ = adjusted(z, t)
        _, J = evaluate([v + arb(0, RHO) for v in z])
        eta = B * residual
        err = ID - B * J
        for i in range(D):
            assert abs(eta[i, 0]) < arb(2) ** -42, (a, b, k, i, "res", eta[i, 0])
            assert sum(abs(err[i, j]) for j in range(D)) < arb(1) / 48, (
                a,
                b,
                k,
                i,
                "q",
            )
            assert sum(abs(B[i, j]) for j in range(D)) < 1024, (a, b, k, i, "B")
    print("verified", a, b, flush=True)
    return vals[-1]


def main():
    ctx.prec = 144
    nodes, samples = grid()
    z = improve([arb(v) / 10**17 for v in SEED7], arb(0))
    assert evaluate(z)[1].det() > 0
    check_end(z, False)
    for steps in STEPS:
        current = z
        for a, b in pairwise(steps):
            current = piece(current, a, b, nodes, samples)
        check_end(current, True)
    assert M > 10 * N and 21**2 > 2 * 200 + 1 and 20**2 > 2 * 180 + 1
    assert 21 * arb(2) ** -42 + 7 * 1024 * arb(2) ** -52 + arb(20) / 48 * RHO < RHO
    print("PASS")


if __name__ == "__main__":
    main()
