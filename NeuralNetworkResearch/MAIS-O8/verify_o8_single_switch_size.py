"""Exact affine exclusions for SINGLE-SWITCH-SIZE.md."""
from fractions import Fraction as Q
from verify_o8_bounded_offsets import data, sectors, n2, dot, cross, intersect


def small(L):
    D = data(L)
    X = [x for x, y in D]
    probe = (1, (L+1)//2, 0)
    total = both = few = 0
    live = []
    for i, (x, y) in enumerate(D):
        if y > 0:
            continue
        for J in sectors(X, i):
            total += 1
            if {D[j][1] for j in J} != {-1, 1}:
                continue
            both += 1
            S = sum(abs(X[j][1]-X[j][2]) for j in J)
            if S**2 >= 8*n2(x):
                continue
            few += 1
            H = tuple(sum(X[j][k]*D[j][1] for j in J) for k in range(3))
            T = tuple(sum(X[j][k] for j in J if X[j][2] == L) for k in range(3))
            for sign in (1, -1):
                u, v = cross(x, H), cross(x, T)
                constraints = [(sign*dot(u, probe), sign*dot(v, probe), False),
                               (dot(H, x), dot(T, x), False),
                               (n2(x)-dot(H, x), -dot(T, x), False)]
                for j, z in enumerate(X):
                    if i == j:
                        continue
                    a = sign if j in J else -sign
                    constraints.append((a*dot(u, z), a*dot(v, z), True))
                # change t=(1-eps)*L/eps to eps
                result = intersect([(Q(L*b), Q(a-L*b), t) for a, b, t in constraints])
                if result:
                    live.append((x, H, T, result))
    assert not live, live
    return total, both, few



if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    rem = []
    for p in range(2, 10):
        for c in range(1, p):
            S = sum(abs(i-j) for i in range(p+1) for j in range(1, c+1))-(p-c)
            if S*S < 8*n2((1, p, c)):
                rem.append((p, c))
    assert set(rem) == {(p, 1) for p in range(2, 9)} | {(3, 2), (4, 2)}
    expected = [(124, 90, 26), (308, 242, 30), (638, 523, 40),
                (1194, 999, 52), (2054, 1745, 60), (3316, 2846, 70)]
    for L, target in enumerate(expected, 4):
        found = small(L)
        print('L', L, found)
        assert found == target
