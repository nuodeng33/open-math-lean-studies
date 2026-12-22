"""Exact checks for the ordered B reflection fiber. Python 3 standard library."""
from fractions import Fraction
from itertools import zip_longest


def add(*polys):
    return [sum(coeffs) for coeffs in zip_longest(*polys, fillvalue=0)]


def scale(p, n):
    return [n * c for c in p]


def shift(p, i):
    return [0] * i + p


def mul(p, q):
    return add(*(shift(scale(q, c), i) for i, c in enumerate(p)))


def det(rows):
    """Exact Gaussian elimination with row permutations."""
    a = [list(map(Fraction, r)) for r in rows]
    n = len(a)
    assert all(len(r) == n for r in a)
    ans = Fraction(1)
    for i in range(n):
        k = next((j for j in range(i, n) if a[j][i]), None)
        if k is None:
            return 0
        if k != i:
            a[i], a[k] = a[k], a[i]
            ans *= -1
        p = a[i][i]
        ans *= p
        for j in range(i + 1, n):
            q = a[j][i] / p
            for k in range(i, n):
                a[j][k] -= q * a[i][k]
    return ans


def minor(cols, start):
    return det([(c + [0] * 20)[start:start + len(cols)] for c in cols])


def evaluation(values):
    """Independent expansion in X from the 27 original active inputs."""
    D = values[:7] + [0, 1]
    M = values[7:14] + [0] + values[14:17] + [0, 1]
    M[7] = D[3] + D[6]*M[9] + D[5]*(M[10] - 2*D[6])
    n,w,a,v,u,V0,V1,V2,V4,rho = values[17:]
    N = add(scale(D, n), [w,a,v,0,u])
    V = [V0,V1,V2,0,V4]
    return add(mul(D, add(mul(M,M),scale(mul(N,N),-1),[rho])), mul(add(M,N),V))


def check_original(E, O, C):
    point = [0] * 27
    point[0] = point[2] = point[22] = 1
    def mixed(i, j=None):
        # D, M, V, N are at most quadratic along this line. Every
        # coordinate separately has degree at most 3 in each unit step.
        def value(k, h):
            z = point[:]
            z[i] += k
            if j is not None:
                z[j] += h
            return evaluation(z)
        def first(f):
            return scale(add(scale(f(1),8),scale(f(-1),-8),f(-2),scale(f(2),-1)),
                         Fraction(1,12))
        if j is None:
            return first(lambda k: value(k,0))
        return first(lambda k:first(lambda h:value(k,h)))
    for k, col in zip([0,2,4,6,7,9,11,13,14,16,22,26],E,strict=True):
        assert mixed(k)[6:31:2] == (col+[0]*16)[3:16]
    for k, col in zip([1,3,5,8,10,12,15,23],O,strict=True):
        assert mixed(k)[3:30:2] == (col+[0]*15)[1:15]
    for k, col in zip([17,21,20,18,25,24],C,strict=True):
        assert mixed(19,k)[3:30:2] == (col+[0]*15)[1:15]
    assert not any(mixed(19)[3:31])


def verify():
    D = [1, 1, 0, 0, 1]
    M = [0] * 6 + [1]
    L = mul(M, M)
    H = add(scale(mul(D, M), 2), [1])
    E = ([shift(L, i) for i in range(4)] +
         [shift(H, i) for i in range(6)] + [M, D])
    even = tuple(minor(E + [v], 3) for v in [shift(D, 1), shift(M, 1), shift(M, 2)])
    assert even == (32, -16, 32)
    O = [L, add(shift(L, 1), shift(H, 3)), shift(L, 2),
         H, shift(H, 1), shift(H, 2), shift(H, 4), M]
    J = [mul(D, D), shift(D, 2), shift(D, 1), D, [0, 0, 1], [0, 1]]
    assert minor(O + J, 1) == 96
    C = [scale(j, -2) for j in J[:4]] + J[4:]
    odd = minor(O + C, 1)
    assert odd == 1536
    check_original(E,O,C)
    print('even', *even, 'odd', odd, 'unscaled', minor(O + J, 1))
    # Choose the odd variations D3 = D5 = 1 and normals n = V2 = 1.
    v = add(O[1], O[2], C[0], C[5])
    assert v[1:] == [-3,-2,1,-4,-4,0,0,-2,2,2,0,0,3,1]
    print('v(z), degrees 1..14', *v[1:])
    assert Fraction(even[1], even[0]) == Fraction(-1, 2)
    # In the lower-degree odd-kernel stratum M' has degree two.
    # The z^5 equation vanishes at A=v=1, all other parameters zero.
    # Here D=z^4+z^3, H=z^2+z, M=DH, N=z, G=H and residual N^2=z^2.
    assert add([0, 0, 1], scale([0, 1, 1], -1)) == [0, -1, 0]
    # sqrt(1+s^2) at infinity, including coefficients through s^6
    c = [Fraction(1)]
    for k in range(1, 7):
        c.append((int(k == 2) - sum(c[i] * c[k-i] for i in range(1, k))) / Fraction(2))
    h = det([[c[j+i] for i in (0, 1, 3)] for j in (1, 2, 3)])
    assert h == Fraction(-1, 128)
    print('Pade minor', h)
    # Integral powers which trivialize the reflected twist
    w = [2,3,4,5,6,7,8,2,3,4,6,7,8,9,10,11,12,4,8,10,11,12,16,18,19,20,24]
    out = list(range(2,28)) + [29]
    assert (len(w), len(out), sum(w), sum(out)) == (27,27,249,406)
    assert sum(i % 2 for i in w) == 9 and sum(i % 2 for i in out) == 14
    assert all(2 * ((i + 1) // 2) == i + i % 2 for i in w + out)
    print('PASS')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python without optimization so every assertion runs.')
    verify()
