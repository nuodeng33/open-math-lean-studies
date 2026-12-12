"""Exact checks for the alternation argument and the probe-tie exclusions."""
from fractions import Fraction as Q
from verify_o8_bounded_offsets import data, dot, cross, prim, mul


def exclusions(L):
    X = (1, (L+1)//2, 0)
    D = data(L)
    rays = {mul(s, prim(cross(X, x))) for x, _ in D for s in (1, -1)}
    hits, persistent = set(), []
    for u in rays:
        row = [(x, y, dot(u, x)) for x, y in D if dot(u, x) > 0]
        if not row:
            continue
        T = sum(z for x, y, z in row if x[2] == L)
        R = sum(y*z for x, y, z in row if x[2] < L)
        if T == 0:
            if R == 0:
                persistent.append(u)
        elif R <= -T:
            eps = Q(L*T, (L-1)*T-R)
            assert 0 < eps <= 1 and (L*(1-eps)+eps)*T+eps*R == 0
            hits.add(eps)
    return sorted(hits), persistent


def check():
    for L in range(4, 65):
        B = 2*L+1
        N = L*L
        eta = Q(1, 512*B**3)
        theta = Q(1, 16*N)
        assert eta**2*B**2/4 < theta/32
        assert 1-theta/8-Q(1, 4) > theta
        assert 2*N*theta*Q(10, 9)**3 < 1
    for L in range(4, 17):
        hits, persistent = exclusions(L)
        assert not persistent
        if L == 4:
            assert hits == [Q(4, 11), Q(16, 25), Q(48, 67), Q(24, 29), Q(13, 14)]
        print("length", L, "exception count", len(hits),
              "first", hits[0], "eps=1/50 excluded", Q(1, 50) in hits)
    assert exclusions(17)[1]  # the persistent-ray test cannot just be suppressed


if __name__ == "__main__":
    check()
