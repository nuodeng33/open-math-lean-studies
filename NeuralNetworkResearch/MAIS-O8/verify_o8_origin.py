"""Finite exact checks for ORIGIN-AND-TOP-ROW.md. Run with Python 3."""
from fractions import Fraction as Q


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def total(vectors):
    return tuple(map(sum, zip(*vectors)))


def check(L):
    X = (1, L-1, L)
    negatives = {(1, p, c) for p in range(2, L+1) for c in range(1, p)}
    partners = set()
    for c in range(1, L):
        for p in range(c):
            y = (1, c+1, p+1)
            partners.add(y)
            assert dot(X, y)-dot(X, (1, p, c)) == 2*L-1-(c-p) > 0
            # z=r-d. Difference on the r and d basis vectors.
            for r, d in [(1, 0), (0, 1)]:
                u = (0, r, r-d)
                assert dot(u, y)-dot(u, (1, p, c)) == 2*r+(c-p-1)*d
    assert partners == negatives
    R = Q(dot(X, total(negatives)), dot(X, X))
    D = max(R, Q(2*(L+1), 3))
    for P in range(2, L+1):
        U = total((1, q, L) for q in range(P))
        V = total(x for x in negatives if x[1] <= P)
        assert U == (P, P*(P-1)//2, P*L)
        assert V == (P*(P-1)//2, P*(P-1)*(P+1)//3, P*(P-1)*(P+1)//6)
        assert all(3*v <= 2*(L+1)*u for v, u in zip(V, U))
    eps = L/(L-1+D)
    assert L-(L-1)*eps == D*eps
    if L == 4:
        assert R == Q(53, 13) and eps == Q(13, 23) > Q(28, 55)
    return len(partners), L-1, eps


if __name__ == "__main__":
    rows = [check(L) for L in range(4, 65)]
    print("L=4..64, matched pairs", sum(r[0] for r in rows),
          "prefix comparisons", sum(r[1] for r in rows))
    print("L=4 strict sufficient cutoff", rows[0][2])
