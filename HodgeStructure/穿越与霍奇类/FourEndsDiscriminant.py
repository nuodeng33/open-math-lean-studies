"""A four-end pencil. Evaluate the binary quintic discriminant by an exact
Sylvester determinant, with independent interpolation for the ten ordinary nodes.
No external dependencies. Run without -O.
"""
from fractions import Fraction as Q
if not __debug__:
    raise SystemExit("Run without -O.")


def det(M):
    a = [[Q(x) for x in row] for row in M]
    n = len(a)
    d = Q(1)
    for i in range(n):
        k = next((k for k in range(i, n) if a[k][i]), None)
        if k is None:
            return Q(0)
        if k != i:
            a[i], a[k] = a[k], a[i]
            d = -d
        d *= a[i][i]
        for j in range(i+1, n):
            r = a[j][i]/a[i][i]
            a[j] = [x-r*y for x, y in zip(a[j], a[i])]
    return d


def res(f, g):
    # Coefficients in descending order. Degrees fixed, including leading zeros.
    rows = []
    for p, q in ((f, g), (g, f)):
        for i in range(len(q)-1):
            rows.append([0]*i + p + [0]*(len(q)-2-i))
    return det(rows)


def deriv(p):
    return [x*(len(p)-i-1) for i, x in enumerate(p[:-1])]


def eval_at(p, t):
    z = 0
    for x in p:
        z = t*z+x
    return z


def mul_linear(p, root):
    return [x-root*y for x, y in zip(p+[0], [0]+p)]


def interpolate(xy):
    a = [Q(0)]*len(xy)
    for x, y in xy:
        b = [Q(1)]
        for t, _ in xy:
            if t != x:
                b = mul_linear(b, t)
        k = y/eval_at(b, x)
        a = [u+k*v for u, v in zip(a, b)]
    return a


def specialize(t):
    # H = z²+(2y+4x)z+3y²+5xy+6x²
    P = t*(t-2)*(t+2)
    a, b, c = 1, 2+4*t, 3+5*t+6*t*t
    f = [t+1, 0, 0, P*a, P*b, P*c]
    R = res(f, [3*a, 4*b, 5*c])/c
    if t != -1:
        assert res(f, deriv(f))/(t+1) == P**4*(t+1)**2*R
    return R


def check():
    r = interpolate([(t, specialize(t)) for t in range(3, 14)])
    assert all(eval_at(r, t) == specialize(t) for t in range(-18, 19))
    assert res(r, deriv(r)) != 0 and all(x.denominator == 1 for x in r)
    assert r[0] == 5**5*6**4 and eval_at(r, -1)
    for e in (-2, 0, 2):
        assert eval_at(r, e) == 5**5*(e+1)**2*(3+5*e+6*e*e)**4
    c1 = -256*eval_at(r, 0)/r[0]
    c2 = -27*eval_at(r, 2)/eval_at(r, -2)
    assert c1 == -256*Q(3, 6)**4 and c2 == -243*Q(37, 17)**4
    print("Residual polynomial, descending coefficients:", [int(x) for x in r])
    print("Product constants:", c1, c2)


if __name__ == "__main__":
    check()
