"""Exact finite checks for PROBE-TIES-ALL-LENGTHS.md. No simulation."""
from fractions import Fraction as Q


def zero_slope(L):
    h = (L+1)//2
    J = [(p, c) for p in range(h+1, L+1) for c in range(1, L+1) if c != p]
    T = sum(p-h for p, c in J if c == L)
    R = sum((1 if c > p else -1)*(p-h) for p, c in J if c != L)
    assert T > 0 and -R >= T
    # Sum against Y=(1,h,1). Include tied negatives with full weight.
    signed = sum((1+h*p+c)*(-R if c == L else T)*(1 if c > p else -1) for p, c in J)
    return signed - T*sum(1+h*h+c for c in range(1, h))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def sweep(L):
    h = (L+1)//2
    X = (1, h, 0)
    v = (0, -1, 1)
    pts = [((1, p, c), 1 if c > p else -1) for c in range(1, L+1)
           for p in range(L+1) if p != c]
    slopes = {Q(h-p, c) for (_, p, c), y in pts if y < 0}
    nrows = 0
    for slope in slopes:
        t, s = slope.numerator, slope.denominator
        D = 1+h*h+slope
        for direction in [1, -1]:
            row = [(x, y, direction*(s*(x[1]-h)+t*x[2])) for x, y in pts]
            J = [(x, y, z) for x, y, z in row if z > 0]
            if {y for _, y, _ in J} != {-1, 1}:
                continue
            R = sum(y*z for x, y, z in J if x[2] < L)
            T = sum(z for x, y, z in J if x[2] == L)
            if R+T > 0 or (not T and R):
                continue
            # If T=0, the strict gradient involves no top weight.
            W = Q(-R, T) if T else Q(1)
            G = tuple(sum((W if x[2] == L else 1)*x[d]*y for x, y, _ in J)
                      for d in range(3))
            nrows += 1
            assert dot(G, (-h, 1, slope)) == 0
            if direction == -1:
                assert slope > 1 and dot(X, G) < 0
            else:
                assert -Q(1, 2) < slope < 1
            tied = [x for x, y, z in row if z == 0 and y == -1]
            for x, y, z in row:
                if z:
                    continue
                A = 1 + x[2]*h*(1-slope)/D
                B = (1+h*h+slope*slope)/D
                assert A > 0 and B > 0
                assert dot(x, G) == A*dot(X, G)+x[2]*B*dot(v, G)
            if dot(X, G) >= 0:
                assert (1, h-t, s) in tied
                for x in tied:
                    assert dot(x, G) > sum(dot(x, y) for y in tied)
    return nrows


if __name__ == "__main__":
    minima = [zero_slope(L) for L in range(4, 17)]
    assert minima == [32, 56, 323, 483, 1596, 2196, 5490, 7170,
                      15100, 19020, 35637, 43701, 75208]
    print("L=4..16 zero-slope products:", minima)
    print("L=4..32 balanced oriented slopes:", sum(sweep(L) for L in range(4, 33)))
