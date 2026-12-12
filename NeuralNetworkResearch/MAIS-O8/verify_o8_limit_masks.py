"""Exact finite checks for the L=4 nonzero limit rays and general origin signs."""
from fractions import Fraction as Q
from verify_o8_bounded_offsets import data, dot, param_single, multitied


def origin_checks(L):
    def functional(x):
        b, p, c = x
        return 2*b - (c-p) - Q(p, L-1)
    for x, y in data(L):
        _, p, c = x
        if y < 0:
            assert -functional(x) < 0
            assert dot((0, -1, 1), (1, c, p)) > 0
        elif c == L:
            assert functional(x) == Q((L-2)*(1-(L-p)), L-1) <= 0
        else:
            j = c-p
            assert functional(x)-functional((1, c+1, p+1)) == -2*j + Q(j+1, L-1) < 0


def minimum(u, e):
    # Scale the limiting gradient sum by 16*den(e). Every positive
    # tie is off, every negative tie on, minimizing all gate products.
    D = data(4)
    active = [(x, y) for x, y in D if dot(u, x) > 0 or (dot(u, x) == 0 and y < 0)]
    G = tuple(sum((e.numerator + 4*(e.denominator-e.numerator)*(x[2] == 4))*y*x[k]
                  for x, y in active) for k in range(3))
    assert dot(u, G) == 0
    return min(dot(G, x) for x, _ in D if dot(u, x) == 0)


def check_four():
    probe = (1, 2, 0)
    rows, degenerate = param_single(4)
    assert not degenerate and len(rows) == 15
    counts = 0
    for (_, p, c), sign, r, z, interval in rows:
        if sign == 1:
            counts += 1
            for e in interval[:2]:
                assert (2-p)*(r[0]+e*r[1]) - c*(z[0]+e*z[1]) < 0
        if interval[0] < Q(28, 55):
            assert (p, c, sign) == (0, 3, -1)
            for e in (Q(1, 2), Q(1)):
                assert 11*(r[0]+e*r[1]) == 3*(z[0]+e*z[1]) < 0
    assert counts == 11
    n, s, exceptional, persistent = multitied(4)
    assert (n, s, len(exceptional), persistent) == (134, 5, 19, [(16, -1, -4)])
    low, high = {}, {}
    for e, rays in sorted(exceptional.items()):
        for u in rays:
            if e < Q(28, 55):
                low[e] = min(low.get(e, 10**10), minimum(u, e))
            elif dot(u, probe) >= 0:
                high[e] = min(high.get(e, 10**10), minimum(u, e))
    assert list(low.values()) == [1256, 320, 436, 1096, 1176, 128, 2104, 2424, 445]
    assert high == {Q(6, 11): 376, Q(12, 17): 420, Q(24, 29): 756}
    print("L=4 positive-readout single-tie endpoint checks", 2*counts)
    print("scaled multi-tie minima", [(str(e), v) for e, v in {**low, **high}.items()])


if __name__ == "__main__":
    for length in range(4, 65):
        origin_checks(length)
    print("origin functional and paired signs L=4..64 passed")
    check_four()
