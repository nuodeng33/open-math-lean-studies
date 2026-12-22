"""Direct dyadic verification of all three six-product charts at the third drop."""

from pathlib import Path

from dyadic_chart import J0, J1, UNIT, Poly, refine, verify
from odd_flag import multiply, power, region

if not __debug__:
    raise RuntimeError("enable assertions")
slots = [3, *range(5, 31)]


def chart(tag, x, omega):
    def mult(P, Q):
        return multiply(P, Q, omega)

    def lin(begin, indices):
        return sum((power(i) * x[j] for j, i in enumerate(indices, begin)), Poly([J0]))

    if tag == "A":
        a, b, w, d, e = x[:5]
        H = power(8) + lin(0, [6, 5, 3])
        T = power(12) + lin(3, [10, 9]) + lin(5, [6, 5, 3])
    else:
        a, b, w, d, e = x[0], x[1], x[3], x[7], x[8]
        H = power(8) + lin(0, [6, 5, 4, 3, 2, 1, 0])
        T = power(12) + lin(7, [10, 9, 8, 6, 5, 4, 3, 2, 1, 0])
    T = T + power(7) * (w + a * (e - b) + b * (d - a))

    def guard(u, v):
        return w - a * v - b * u + u * v + u * v

    guards = [b, guard(d - a, e - b)]
    if tag == "A":
        P = power(4) + lin(8, [2, 1])
        M = mult(T + H * x[10], P) + T * x[11] + lin(12, [8, 6, 5, 4, 3, 2, 1, 0])
        N = T * x[20] + H * x[21] + lin(22, [4, 2, 1])
        Y = mult(M, M) - mult(N, N) + T * x[25] + H * x[26]
        guards.extend([x[9], x[20], guard(x[8], x[9])])
    else:
        U = H * x[17] + lin(18, [4, 2, 1])
        V = lin(22, [4, 2, 1, 0])
        if tag == "B":
            J = U + power(0) * x[21]
            Y = mult(H, mult(T, T) - mult(J, J)) + mult(T + J, V) + H * x[26]
        else:
            assert tag == "C"
            Y = mult(H, mult(T, T) - mult(U, U) + H * x[21] + V) + T * x[26]
        guards.append(x[17])
    assert len(Y.c) == 33 and Y[32].v.c == UNIT and not Y[32].v.r and not Y[32].d
    assert Y[31].v.bound() == 0
    return [Y[k] for k in slots], guards


def run(line):
    tag, *seed = line.split()
    assert len(seed) == len(slots) == 27
    fixed = 23 if tag == "A" else 19

    def test(x):
        rows, _ = chart(tag, x, J0)
        rows[slots.index(29)] = x[fixed] - J1
        rows[slots.index(27)] = rows[slots.index(27)] - J1
        return Poly([*rows, J1])

    center = refine(test, [int(v) * UNIT // 10**16 for v in seed], 5)
    print("History", tag)
    verify(test, center, 52, 20, 140, 2)
    region(lambda x, q: chart(tag, x, q), center, slots.index(29), slots.index(27))
    return tag


if __name__ == "__main__":
    seeds = Path(__file__).with_name("odd-six-seeds.txt").read_text(encoding="ascii")
    assert [run(z) for z in seeds.splitlines()] == list("ABC")
    print("PASS: all three actual six-product histories.")
