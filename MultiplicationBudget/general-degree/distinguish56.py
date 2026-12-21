"""Independent incidence ranks for repeated degree sets at degree 56."""

from inverse_jet import X, data, diff, lin, mul, newpoint, plus, rank, trim


def check(index, space, pair0, pair1, expected):
    def product_space(pair):
        a, b = pair
        return space + [
            mul(u, v)
            for u in space
            for v in space
            if len(trim(u)) <= a + 1 and len(trim(v)) <= b + 1
        ]

    def dim(columns):
        assert max(map(len, columns)) <= 57
        return rank([v + [0] * (57 - len(v)) for v in columns])

    left = product_space(pair0)
    right = product_space(pair1)
    result = (dim(left), dim(right), dim(left + right))
    print(index, index + 1, result)
    assert result == expected


def main():
    z = newpoint(55)
    _, _, H, _, V, F, G, _ = data(z)
    check(41, V + [G, F], (24, 8), (20, 12), (25, 22, 26))
    check(43, V + [G, F], (24, 4), (20, 8), (22, 21, 24))

    S = V[1:]
    E = S[1:-1]
    A = mul(plus(H, lin(z[8:11], E)), plus(H, lin(z[11:14], E)))
    B = mul(plus(A, lin(z[14:18], S[:-1])), plus(X(4), lin(z[18:20], E[1:])))
    old = S[:-1] + [A]

    def pair(j):
        return mul(
            plus(B, lin(z[j : j + 5], old)), plus(B, lin(z[j + 5 : j + 10], old))
        )

    f, g = pair(20), pair(30)
    d = trim(diff(f, g))
    assert len(d) == 37
    check(28, S + [A, B, d, f], (40, 16), (36, 20), (33, 29, 34))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
    print("PASS")
