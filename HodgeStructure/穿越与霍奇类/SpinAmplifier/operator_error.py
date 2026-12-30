"""Independent exact checks of the two-route extremum in Note 114."""
from kummer_packets import points, quad
from words import dual, phases
from kummer_packets import packet
from competition import chi


def check():
    # Check all sign functions of degree <= 2 that fix the constant coordinate.
    assert min(16-word.bit_count() for word in quad if (word & 1) == 0) == 4
    # Integer numerator codes 0,...,15 have x_1 as the low bit.
    A = [x ^ (x >> 3) for x in points]
    def sign(x):
        a, b, c, d = [(x >> i) & 1 for i in range(4)]
        return (-1)**(b+c+b*c+a*d)
    assert all(A[x] == x and (sign(x) == 1) == (x in (0, 1)) for x in range(8))
    assert all(A[x] != x and A[A[x]] == x and sign(x)*sign(A[x]) == -1
               for x in range(8, 16))
    # The first standard coordinate also admits a two-step realization.
    M = {i: tuple(dual(a, x) for x in points) for i, a in packet().items()}
    phase = phases(39)
    g = [M[33][M[35].index(x)] for x in points]
    h = [M[37][M[39].index(x)] for x in points]
    signs = [phase[M[39].index(x)]*chi(12, M[39].index(x)) for x in points]
    w = [g.index(x) for x in h]
    assert g[1] == h[1] == 1 and signs[1] == 1
    for x in range(2, 16):
        y = w[x]
        assert (x == y and signs[x] == -1) or (w[y] == x and signs[x]*signs[y] == -1)
    print("114 PASS. Minimum four common signs, sharp two-route bound.")


if __name__ == "__main__":
    check()
