"""Optional checks of the singular Horner lift. Python standard library."""

from math import comb, prod

if not __debug__:
    raise RuntimeError("Enable assertions")


PRIME = 1009


# Polynomials in X, epsilon, tau modulo (epsilon^2,tau^2), where tau
# varies one ordinary parameter. An integer key is degree,epsilon,tau.
def add(*terms):
    out = {}
    for a in terms:
        for j, u in a.items():
            out[j] = (out.get(j, 0) + u) % PRIME
    return {j: u for j, u in out.items() if u}


def negative(a):
    return {j: -u for j, u in a.items()}


def mul(a, b):
    out = {}
    for (i, e, t), u in a.items():
        for (j, f, s), v in b.items():
            if e + f < 2 and t + s < 2:
                akey = (i + j, e + f, t + s)
                out[akey] = (out.get(akey, 0) + u * v) % PRIME
    return {j: u for j, u in out.items() if u}


def col(c, k, control):
    D = c * (k + 1)
    target = (2 * D, 0, 0)

    def scalar(key, base=0):
        return add({(0, 0, 0): base, (0, 0, 1): int(control == key)})

    Z = {(0, 0, 0): 1}
    X = {(1, 0, 0): 1}
    eps_x = {(1, 1, 0): 1}
    T = mul(X, X)
    P = [Z]
    for j in range(1, c + 1):
        step = T if j == 1 else mul(T, P[-1])
        P.append(add(step, mul(eps_x, scalar(("b", j)))))

    def readout(name, i, base):
        return add(
            *(mul(P[j], scalar((name, i, j), base if j == 0 else 0)) for j in range(c))
        )

    def offset(i):
        # h_{i+1}(1,...,1) and its derivative in the all-ones direction.
        value = comb(k + 1, i + 1) if i else k
        return add(readout("w", i, value), {(1, 1, 0): (i + 1) * value})

    Y = add(P[c], offset(0))
    for i in range(1, k + 1):
        A = add(P[c], negative(readout("v", i, 1)), negative(eps_x))
        Y = add(mul(A, Y), offset(i))
    assert {j: u for j, u in Y.items() if j[2] == 0} == {target: 1}
    assert all(j[0] <= 2 * D and j[0] % 2 == j[1] for j in Y)
    assert (2 * D, 0, 1) not in Y
    return [Y.get((i, i % 2, 1), 0) for i in range(2 * D)]


def check(c, k):
    labels = [("b", j) for j in range(1, c + 1)]
    labels.extend(("w", i, j) for i in range(k + 1) for j in range(c))
    labels.extend(("v", i, j) for i in range(1, k + 1) for j in range(c))
    n = 2 * c * (k + 1)
    assert len(labels) == n
    pivots = {}
    determinant = 1
    for label in labels:
        row = col(c, k, label)
        for i, v in enumerate(row):
            if not v:
                continue
            if i not in pivots:
                determinant = determinant * v % PRIME
                w = pow(v, PRIME - 2, PRIME)
                pivots[i] = [w * t % PRIME for t in row]
                break
            for j in range(i, n):
                row[j] = (row[j] - v * pivots[i][j]) % PRIME
    assert len(pivots) == n
    expected = pow(
        (k + 1) * prod(i * comb(k + 1, i) for i in range(1, k + 1)), c, PRIME
    )
    assert (determinant**2 - expected**2) % PRIME == 0
    print(
        "c",
        c,
        "k",
        k,
        "degree and rank",
        n,
        "absolute determinant mod",
        PRIME,
        expected,
    )


if __name__ == "__main__":
    for pair in [(1, 0), (1, 4), (2, 1), (3, 2), (5, 3), (4, 7), (9, 8)]:
        check(*pair)
    print("PASS")
