"""Finite, exact checks for note 14. No third-party packages required."""
from fractions import Fraction as F
from math import prod
from itertools import product


def multiply(a, b, reduce):
    out = {}
    for e, c in a.items():
        for d, v in b.items():
            u = tuple(i+j for i, j in zip(e, d, strict=True))
            t, sign = reduce(u)
            if sign:
                out[t] = out.get(t, 0) + sign*c*v
    return {u: c for u, c in out.items() if c}


def check_r(r):
    m = 4*r-3
    caps = [2*r] + [2*m]*(r-1)

    def reduce(e):
        return e, int(all(i < j for i, j in zip(e, caps, strict=True)))

    def vec(x, i=0, y=0):
        z = [x]+[0]*(r-1)
        z[i] += y
        return tuple(z)

    b = [F(1)]
    for j in range(1, 2*r):
        b.append(b[-1]*(F(3, 2)-j)/j)
    # Independent of the quotient: the first 2r coefficients square to 1+T.
    assert [sum(b[i]*b[k-i] for i in range(k+1)) for k in range(2*r)] == (
        [1, 1]+[0]*(2*r-2))
    all_u = [{vec(r): F(1)}]
    for i in range(1, r):
        g = {vec(j, i, m+1-2*j): b[j] for j in range(2*r)}
        assert min(min(a) for a in g) == 0
        all_u += [{vec(0, i, m): F(1)}, g]
    assert len(all_u) == 2*r-1
    acc = {vec(0): F(1)}
    # After multiplication by each y_i^m, keep only the terms of g_i that
    # can still reach the final product. The residual bound needs one x per leaf.
    for j, u in enumerate(all_u):
        assert not multiply(u, u, reduce)
        acc = multiply(acc, u, reduce)
        if j > 0 and j % 2 == 0 and r > 7:
            left = r-1-j//2
            acc = {e: c for e, c in acc.items() if e[0]+left < 2*r}
    expected = {tuple(v-1 for v in caps): F(1, 2**(r-1))}
    assert acc == expected
    return len(all_u), prod(caps), next(iter(acc.values()))


def check_16():
    def reduce(e):
        i, j = e
        s = (-1)**(i//4)
        j += 4*(i//4)
        i %= 4
        if i >= 2 and j >= 2 or j >= 6:
            return (i, j), 0
        return (i, j), s
    basis = [(i, j) for i, j in product(range(4), range(6)) if reduce((i, j))[1]]
    assert len(basis) == 16
    a, b, c = {(2, 0): 1, (0, 2): 1}, {(2, 0): 1, (0, 2): -1}, {(1, 1): 1}
    mul = lambda p, q: multiply(p, q, reduce)
    for u in (a, b, c):
        assert not mul(u, u)
    assert mul(mul(a, b), c) == {(1, 5): -2}
    # Direct associativity and relation checks on the full multiplication table.
    mono = [{u: 1} for u in basis]
    for x, y, z in product(mono, repeat=3):
        assert mul(x, mul(y, z)) == mul(mul(x, y), z)
    for x in mono:
        assert not mul(x, {(4, 0): 1, (0, 4): 1})
        assert not mul(x, {(2, 2): 1})
    print("Length 16: associative basis table, 3 squares zero, product = -2*x*y^5")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_16()
    for r in range(1, 21):
        k, length, coeff = check_r(r)
        if r <= 5 or r == 20:
            print(f"r={r}, k={k}, size={length}, top coefficient={coeff}")
    print("PASS: exact box checks for r=1..20, no general lower bounds inferred")
