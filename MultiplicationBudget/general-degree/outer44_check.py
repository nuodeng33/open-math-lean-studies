"""Finite series checks on the exterior roots without formal inverse formulas."""

from itertools import combinations

from flint import nmod_poly

p = 65537


def poly(a):
    return nmod_poly(a, p)


def root(Y, W, n):
    # Leading series of (Y/W)^(1/n), with degree in X taken out.
    Z = poly([1])
    for i in range(1, 22):
        a = int((Z.pow_trunc(n, i + 1) * W - Y)[i])
        Z[i] = (-a * pow(n, -1, p)) % p
    return Z


def inverse(Y, W):
    # Set X=omega*r/t, solve t^44 Y(X)=t^12 W(X), omega=1.
    R = poly([1])
    for i in range(1, 22):
        a = 0
        r = poly([1])
        for d in range(45):
            if 44 - d <= i:
                a += int(r[i - 44 + d]) * int(Y[44 - d])
            if d <= 12 and 12 - d <= i:
                a -= int(r[i - 12 + d]) * int(W[12 - d])
            r = (r * R).truncate(i + 1)
        R[i] = -a * pow(32, -1, p) % p
    return R


def check(n):
    Y = poly([1, 0, *[(j * n * n + 17 * n - j**3) % p for j in range(2, 45)]])
    W = poly([1, 0, *[(37 * n * j - j**2 + n) % p for j in range(2, 13)]])
    B = inverse(Y, W)
    # Constant moments of the large roots of one branch.
    for j in (2, 3, 5):

        def log(q, j=j):
            return int(q[j]) - (int(q[2]) * int(q[3]) if j == 5 else 0)

        assert (int(B.pow_trunc(j, j + 1)[j]) * 32 + j * (log(Y) - log(W))) % p == 0
    roots = [pow(3, 2048 * i, p) for i in range(32)]
    assert len(set(roots)) == 32 and all(pow(x, 32, p) == 1 for x in roots)
    rr = B.inverse_series_trunc(22)

    def test(sub):
        orbits = [roots[i + 8 * j] for i in sub for j in range(4)]
        M = [poly([1])]
        for a in orbits:
            t = poly([0, *[(int(rr[j]) * pow(a, -j - 1, p)) % p for j in range(16)]])
            M.append(poly([]))
            for j in range(len(M) - 1, 0, -1):
                M[j] = (M[j] - M[j - 1] * t).truncate(17)
        for m in (4, 8, 16):
            C = sum(pow(a, -m, p) for a in orbits) % p
            if C:
                break
        z = (-C * pow(m, -1, p)) % p
        assert z
        A = root(Y, W, 32 // m)
        for j in range(1, len(M)):
            assert not M[j].truncate(m)
            assert int(M[j][m]) == (z * int(A[m - j]) % p if j <= m else 0)
        assert int(B[m + 1]) * C % p == z * int(A[m + 1]) % p

    for sub in combinations(range(8), 4):
        test(sub)
    for sub in ((0, 1, 2, 3, 4), (0, 2, 4), (0, 1, 5)):
        test(sub)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for i in range(1, 6):
        check(i)
    print("365 direct series checks for the centered and low polynomial moments passed")
