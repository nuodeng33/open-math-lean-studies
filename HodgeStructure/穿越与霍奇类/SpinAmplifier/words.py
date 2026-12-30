"""Two successive marked transforms over the intermediate Kummer surface."""
from collections import Counter
from itertools import product
from kummer_packets import packet, v0, points, polar
from competition import chi, signed, dual

if not __debug__:
    raise RuntimeError("Run without -O.")


def phases(v):
    s = signed(v)
    z = [sum(chi(a, x)*s[x] for x in points) for a in points]
    assert set(z) == {-4, 4}
    return [n//4 for n in z]


def word_data():
    A = packet()
    M = {v: tuple(dual(a, i) for i in points) for v, a in A.items()}
    allowed = [(v, w) for v, w in product(M, repeat=2) if polar(v, w)]
    assert len(allowed) == 28*12
    cnt = Counter()
    for v, w in allowed:
        assert v ^ w in M
        for a in points[1:]:
            cnt[M[v][a], M[w][a]] += 1
    assert set(cnt) == {(i, j) for i in points[1:] for j in points[1:] if i != j}
    assert set(cnt.values()) == {24}
    for u, U in M.items():
        for j in range(1, 16):
            choices = [v for v, V in M.items() if V[j] == U[j] and v != u]
            assert len(choices) == 3
            for v in choices:
                assert polar(u, v) == 0
                signs = signed(u ^ v)
                amplitudes = {abs(sum(s*chi(i, x) for x, s in enumerate(signs)))
                              for i in points}
                # Affine shifts can give four negative signs and also eight.
                assert amplitudes == {0, 8}

    i, j = 13, v0
    assert (i, j) in allowed
    I, J = phases(i), phases(j)
    X = [I[d]*chi(3, d) for d in points]
    Y = [J[d]*chi(12, d) for d in points]
    assert all((1+X[d])*(1+Y[d]) == (4 if d == 0 else 0) for d in points)
    assert len({tuple(U) for U in ([1]*16, X, Y, [x*y for x, y in zip(X, Y)])}) == 4
    print("110 PASS. Every pair of nonconstant coordinates, ranks of the two quadratic types.")
    print("111 PASS. Four different words give exactly the constant projector.")


if __name__ == "__main__":
    word_data()
