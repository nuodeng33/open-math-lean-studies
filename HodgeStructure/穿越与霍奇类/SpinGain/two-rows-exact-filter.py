"""SpinGain 85-86. Four ranks, all slope tests, and the internal determinants."""
from itertools import product
from sg_exterior import P, ax, degree, endpoint, fm, scale


def row(s, i, q):
    r = 1 - 3*i
    return s*(r + (q if s == 1 else 0)), -r, s*(r + (q if s == -1 else 0))


def det(a):
    return a[0]*a[2] - a[1]**2


def adj(s, a):
    return a[2] + 2*s*a[1] + a[0]


def check():
    for s, t in product((1, -1), repeat=2):
        left, pleft = endpoint(s)
        right, pright = endpoint(t)
        out = fm(left, right)
        rank = 128 - 64*s*t
        assert out[0] == rank
        assert degree(out, 2) == scale(48*(s-t), ax(P[7], -1, P[6]))
        assert fm(pleft, right)[0] == fm(left, pright)[0] == -rank//4
    # All four nonempty proper target-closed subsets. For each density pair
    # both slope contributions are nonpositive and their sum is negative.
    for keep_pp, keep_mm in product((0, 1), repeat=2):
        included = [(1, -1)] + [(1, 1)]*keep_pp + [(-1, -1)]*keep_mm
        assert sum(s*(128-64*s*t) for s, t in included) > 0
        assert sum(s-t for s, t in included) > 0
    tags = list(product((1, -1), (0, 1), (4, -2)))
    checked = active = 0
    for first, second in product(tags, repeat=2):
        a, b = row(*first), row(*second)
        s, i, _ = first
        re = det(a) - det(b)
        im = det([x+y for x, y in zip(a, b)]) - det(a) - det(b)
        assert re*re + im*im > 0
        checked += 1
        if i:
            assert re*adj(s, b) - im*adj(s, a) != 0
            active += 1
    assert (checked, active) == (64, 32)
    print("85-86 PASS. Ranks 64,192,192,64. Four slope tests. 64 determinants, 32 responses.")


if __name__ == "__main__":
    check()
