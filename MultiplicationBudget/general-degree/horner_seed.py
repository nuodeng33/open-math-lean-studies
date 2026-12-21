"""Optional exact first- and second-order checks in HORNER-SEED.md."""

from itertools import zip_longest
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(*terms):
    return [sum(vals) for vals in zip_longest(*terms, fillvalue=0)]


def conv(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                out[i + j] += u * v
    return out


def power(i, val=1):
    return [0] * i + [val]


def det(A):
    # Fraction-free elimination over Z. It suffices here to compare absolute values.
    n = len(A)
    M = [list(row) for row in A]
    assert all(len(row) == n for row in M)
    d = 1
    for j in range(n):
        r = next(i for i in range(j, n) if M[i][j])
        M[j], M[r] = M[r], M[j]
        p = M[j][j]
        for i in range(j + 1, n):
            t = M[i][j]
            for u in range(j + 1, n):
                a = p * M[i][u] - t * M[j][u]
                assert a % d == 0
                M[i][u] = a // d
        d = p
    return abs(d)


def check(c, k):
    n = 2 * c * (k + 1)
    t = power(c)
    U = conv(t, t)
    A = add(U, power(c, -1))
    # Coefficients of the powers of t in the basis 1,t over Z[A].
    f, g = [1], [0]
    for _ in range(2 * k + 2):
        f, g = [0] + g, add(f, g)
    assert f[k + 1] == 1 and g[k + 1] == 0
    assert g[: k + 1] == [comb(2 * k + 1 - j, j) for j in range(k + 1)]
    Z = [add(A, [f[k]], power(c, g[k]))]
    for i in range(1, k + 1):
        Z.append(add(conv(A, Z[-1]), [f[k - i]], power(c, g[k - i])))
    assert Z[k] == power(n)

    def row(a):
        assert not any(a[n:])
        return (a + [0] * n)[:n]

    J = []
    for l in range(c):
        e = power(l)
        for j in range(k + 1):
            y = e
            for _ in range(j):
                y = conv(A, y)
            J.append(row(y))
        for i in range(1, k + 1):
            y = conv(e, Z[i - 1])
            for _ in range(k - i):
                y = conv(A, y)
            J.append(row(y))
        dA = conv(t, e)
        y = dA
        for i in range(1, k + 1):
            y = add(conv(A, y), conv(dA, Z[i - 1]))
        J.append(row(y))
    determinant = det(J)
    expected = k + 1
    for j in range(1, k + 1):
        expected *= comb(2 * k + 1 - j, j)
    assert determinant == expected**c

    # Test (4) on the separate repeated base U-1 with L=t and W=P_c.
    # Append the k*c mixed columns to the elementary span (3).
    A = add(U, [-1])
    phi = [[1]]
    for _ in range(k):
        phi.append(conv(phi[-1], A))
    phi.reverse()
    K = [row(conv(phi[i], power(l))) for i in range(k + 1) for l in range(c)]
    K += [row(power(2 * c * k + c + l)) for l in range(c)]
    for l in range(c):
        R = power(l)
        for j in range(1, k + 1):
            # Propagate the value, first variations along v and u_j, and mixed term.
            y, d, e, h = add(U, [k]), power(c, k), R, [0]
            for i in range(1, k + 1):
                a = comb(k + 1, i + 1)
                b = comb(k + 1, i) if i <= j else 0
                V = power(c, -1)
                E = power(l, -int(i == j))
                y, d, e, h = (
                    add(conv(A, y), [a]),
                    add(conv(A, d), conv(V, y), power(c, (i + 1) * a)),
                    add(conv(A, e), conv(E, y), power(l, b)),
                    add(conv(A, h), conv(V, e), conv(E, d)),
                )
            assert y == power(n) and not any(d) and not any(e)
            rhs = add(
                *(
                    conv(phi[i], power(l + c, -i * comb(k + 1, i)))
                    for i in range(1, j + 1)
                )
            )
            assert row(h) == row(rhs)
            K.append(row(h))
    assert det(K) != 0
    print("c", c, "k", k, "degree", n, "integer determinant", determinant)


if __name__ == "__main__":
    for pair in ((1, 0), (1, 4), (2, 1), (3, 2), (4, 7), (8, 5)):
        check(*pair)
    print("PASS")
