"""Small exact enumeration for the two-point multiplicity table."""

from math import gcd, isqrt


def roots(k):
    while k % 9 == 0:
        k //= 9
    return k if k % 3 else 0


def scan(limit):
    for total in range(2, isqrt(limit) + 1):
        for b in range(1, total // 2 + 1):
            a = total - b
            if gcd(a, b) != 1:
                continue
            for k in range(1, limit // (total * total) + 1):
                A = k * (3 * a * b - a * a - b * b)
                N = k * total * total
                for c in range(1, k * b * b + 1):
                    if roots(k) * (A - 2 * c) % 3 != 1:
                        continue
                    square = k * (10 * c - A)
                    if square < 0 or isqrt(square) ** 2 != square:
                        continue
                    l = isqrt(square)
                    X, Y, Z = k*a*a-c, k*a*b-c, k*b*b-c
                    for s in range(-c, c+1, 2):
                        p, q = l*a-3*s, l*b-3*s
                        if abs(p) > X or abs(q) > Z or (p-X) % 2 or (q-Z) % 2:
                            continue
                        T = l * total
                        if T == 0 and s < 0:
                            continue
                        assert N == 4*c + X + 2*Y + Z
                        assert T == 6*s + p + q
                        assert N*(X + Z - 2*Y) == (X-Z)**2
                        assert N*(p-q) == T*(X-Z)
                        assert T*T == N*(10*c-A)
                        yield (c, s, X, Y, Z, p, q, N, T, A)


if __name__ == "__main__":
    found = sorted(scan(50), key=lambda x: (x[7], -x[1]))
    assert found == [
        (1, 1, 8, 8, 8, 0, 0, 36, 6, 9),
        (1, -1, 8, 8, 8, 6, 6, 36, 6, 9),
        (2, 2, 14, 10, 7, 6, 3, 49, 21, 11),
        (1, 1, 17, 11, 7, -3, -3, 50, 0, 10),
    ]
    print("c s X Y Z p q N T A")
    for row in found:
        print(*row)
