"""The degree-88 real rank witness in MF-25. Standard Python 3.9+.
Run with assertions enabled. No data files, external packages or floating point.
"""

if not __debug__:
    raise RuntimeError("enable assertions")

# Lower witness. Coefficients are polynomials modulo 101 and first derivatives.
# A jet is a dictionary. Its value occupies key -1. Each remaining key
# represents one independently varied weight.
prime = 101


# Sparse polynomial differential in fixed controls, values have key -1.
def addpoly(a, b):
    c = dict(a)
    for j, y in b.items():
        c[j] = (c.get(j, 0) + y) % prime
    return {j: y for j, y in c.items() if y}


def mulpoly(a, b):
    c = {}
    for i, x in a.items():
        for j, y in b.items():
            c[i + j] = (c.get(i + j, 0) + x * y) % prime
    return {j: y for j, y in c.items() if y}


def mon(n, c=1):
    return {-1: {n: c % prime}} if c % prime else {}


def value(i):
    return i.get(-1, {})


def add(*terms):
    c = {}
    for a in terms:
        for j, t in a.items():
            c[j] = addpoly(c.get(j, {}), t)
    return c


def mult(a, b):
    return add(
        {j: mulpoly(t, value(b)) for j, t in a.items()},
        {j: mulpoly(t, value(a)) for j, t in b.items() if j != -1},
    )


def neg(a):
    return mult(mon(0, -1), a)


def new(basis):
    global cursor
    ans = {}
    for u in basis:
        ans[cursor] = value(u)
        cursor += 1
    return ans


def rank(Y, d):
    R = {}
    for j, c in Y.items():
        assert all(i <= d for i in c)
        if j == -1:
            continue
        v = dict(c)
        while v:
            t = max(v)
            if t not in R:
                inv = pow(v[t], -1, prime)
                R[t] = {u: w * inv % prime for u, w in v.items()}
                break
            w = v[t]
            v = addpoly(v, {u: -w * y for u, y in R[t].items()})
    return len(R)


def witness(seed):
    global cursor
    cursor = 0

    def coef():
        nonlocal seed
        seed = (97 * seed + 23) % 1009
        return seed % 7 - 3

    def L(B):
        return add(new(B), *(mult(mon(0, coef()), w) for w in B))

    X = mon(1)
    X2 = mon(2)
    Q = add(mon(4), L([mon(3)]))
    R = add(mon(6), L([mon(5), mon(3)]))
    A = [X, X2, Q]
    S = mult(add(R, L(A)), add(X2, L([X])))
    H = mult(add(S, L(A + [R])), add(R, L(A)))
    F = A + [R]
    B = mult(add(H, L(F + [S])), add(S, L(F)))
    C = add(mult(add(H, L(F + [S])), add(S, L(F))), neg(B))
    J = F + [S, H, C]
    D = mult(add(B, L(J)), add(B, L(J)))
    E = add(mult(add(B, L(J)), add(B, L(J))), neg(D))
    U = J + [B, E]
    G = mult(add(D, L(U)), add(D, L(U)))
    out = L([mon(0)] + U + [D, G])
    return cursor, rank(out, 88), value(out).get(88, 0), max(value(C)), max(value(E))


if __name__ == "__main__":
    result = witness(7)
    print(
        "m=10, degree=88, parameters, rank, leading residue, intermediate degrees:",
        result,
    )
    assert result == (90, 89, 1, 20, 42)
