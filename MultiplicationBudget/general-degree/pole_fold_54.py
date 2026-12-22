"""One check for the generic simple poles of the 54 high projection.
Run beside joint_plane_56.py, or pass its directory as an argument.
"""

import sys
from random import Random

from flint import nmod_mat, nmod_poly

if not __debug__:
    raise RuntimeError("enable assertions")
if len(sys.argv) > 1:
    sys.path.insert(0, sys.argv[1])
from joint_plane_56 import X, chart, dr

p = 1009


def matrix(rows):
    return nmod_mat([[int(x) % p for x in row] for row in rows], p)


def dot(a, b):
    return sum(int(x) * int(y) for x, y in zip(a, b, strict=True)) % p


def main():
    rng = Random(48)
    z = [rng.randint(-2, 2) for i in range(49)] + [0] * 7
    z[0] = z[30] = z[31] = 1
    z[39] = -1
    assert z[48] == 0
    z = [x * X**0 for x in z]
    j = [dr(z, i) for i in range(49)]
    e5 = [1, 0] + [0] * 48
    u = [-2, 1] + [0] * 48
    w = dr(z, 54)

    def rows(y):
        h = [v[:] for v in j]
        for i in range(5):
            h[i][4 - i] += -y if i == 0 else y
        v = z[:]
        v[48] += y
        assert h == [dr(v, i) for i in range(49)]
        return h

    vals = matrix([[matrix(rows(y) + [u]).det()] for y in range(5)])
    A = matrix([[y**i for i in range(5)] for y in range(5)])
    f = nmod_poly([int(t) for t in A.solve(vals).entries()], p)
    roots = sorted(int(r) for r, m in f.roots() if m == 1)
    assert f.degree() == 3 and len(roots) == 3
    print("b54 =", f)
    for y in roots:
        a = rows(y)
        h = matrix([v[2:] for v in a[1:]]).transpose()
        tangent = [1] + [
            int(x) for x in h.solve(matrix([[-x] for x in a[0][2:]])).entries()
        ]
        N = matrix(a + [e5]).transpose().inv().tolist()[-1]
        assert int(N[0]) == 1 and int(N[1]) == 2
        v = z[:]
        v[48] += y
        for i, d in enumerate(tangent):
            v[i] += d * X**64
        F = chart(v, v[54], v[55])
        assert all(int(F[64 + j]) % p == 0 for j in range(7, 55))
        slope = int(F[70]) % p
        assert int(F[69]) % p == (-2 * slope) % p
        half = (dot(N, [F[j + 128] for j in range(5, 55)]) + 2 * slope) % p
        speed = dot(N, w)
        assert h.det() and slope and half and speed and (half - slope) % p
        print(
            "root, high minor, slope, half curvature, speed",
            y,
            h.det(),
            slope,
            half,
            speed,
        )
    print("PASS")


if __name__ == "__main__":
    main()
