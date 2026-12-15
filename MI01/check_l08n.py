"""L08n two rational regressions, not a proof of L08n or the open window.

Run: python3 -I check_l08n.py
No numerical optimizer, non-standard library or floating point arithmetic.
"""
from fractions import Fraction as F


def u(r, s):
    return s / (r*r+r+s)


def f(r, s):
    return r / (r*r+r+s)


def H(r, s):
    return r**3 / (r*r+r+s)


def capped_endpoint():
    R, d, s = F(7, 5), F(1, 2), F(1, 4)
    r = [d, F(2)]
    pi = [F(1, 2)]*2
    v = [F(1, 16), H(r[1], s)]
    U = sum(p*u(x, s) for p, x in zip(pi, r))
    sig = U*R*(R+1)/(1-U)
    assert 0 < s < sig < 1 and 2*d <= R
    derivative = -sig*(2*R+1)/(R**2*(R**2+2*R+3*sig))
    assert u(d, sig) > U-derivative*H(R, sig)
    assert v[0] < H(d, s) and sum(p*y for p, y in zip(pi, v)) <= H(R, sig)
    gamma = [p*u(x, s)/U for p, x in zip(pi, r)]
    assert sum(gamma) == 1
    m1, m2, m3 = [sum(g*x**j for g, x in zip(gamma, r))
                  for j in (1, 2, 3)]
    rho = s/sig
    assert m2+m1 == rho*R*(R+1)
    rem = sum(g*x*(x-R)**2 for g, x in zip(gamma, r))
    assert (R**2+2*R)*(m1-rho*R) == rem-m3+rho*R**3
    assert rem-m3+rho*R**3 >= rem-gamma[0]*d**3 > 0
    assert sum(p*f(x, s) for p, x in zip(pi, r)) > f(R, sig)
    print("cap endpoint", "sigma", sig, "s0", s, "third moment slack", rem-m3+rho*R**3)


def mat(a, b, c, d):
    return (F(a), F(b), F(c), F(d))


def tr(A):
    return A[0]+A[3]


def star(A):
    return A[0], A[2], A[1], A[3]


def add(A, B):
    return tuple(x+y for x, y in zip(A, B))


def scale(c, A):
    return tuple(c*x for x in A)


def mul(A, B, *rest):
    a, b, c, d = A
    e, f0, g, h = B
    U = (a*e+b*g, a*f0+b*h, c*e+d*g, c*f0+d*h)
    return mul(U, *rest) if rest else U


def positive(A):
    return A[1] == A[2] and A[0] > 0 and A[0]*A[3] > A[1]**2


def matrix_anchor():
    # K = 2: X=P, Y=Q, all powers below are exact at rational inputs.
    s = F(1, 2)
    aa, weights = [F(1, 2), F(1)], [F(1, 2)]*2
    nn = [s*a*a/(1+a) for a in aa]
    omega = sum(w*a/(1+a) for w, a in zip(weights, aa))
    a = omega/(1-omega)
    n = sum(w*b for w, b in zip(weights, nn))
    sig = n*(1+a)/a**2
    Z = a*(1+a)*(1+n)
    pi = [w*(1+b)/(1+n) for w, b in zip(weights, nn)]
    Zs = [b*(1+b)*(1+c) for b, c in zip(aa, nn)]
    alpha = Z*sum(p/z0 for p, z0 in zip(pi, Zs))
    zs = [alpha*z0 for z0 in Zs]
    assert sum(pi) == 1 and 0 < s < sig < 1 and alpha > 1
    assert sum(p/z for p, z in zip(pi, zs)) == 1/Z
    assert min(zs) < 1 < Z < max(zs)
    X = mat(2, 0, 0, 1)
    Xi = mat(F(1, 2), 0, 0, 1)
    V = scale(F(1, 5), mat(3, -4, 4, 3))
    Y = mul(V, mat(3, 0, 0, 1), star(V))
    D = mul(mat(1, 0, 0, 2), V)
    U = mul(star(V), mat(1, 0, 0, 2), V)
    Ns = [mat(2, 1, 1, 2), mat(3, -1, -1, 1)]
    assert all(positive(A) for A in [X, Y, U]+Ns)
    assert mul(X, Y) != mul(Y, X) and mul(U, Y) != mul(Y, U)
    assert mul(U, U) == mul(star(D), D)
    C = mul(Xi, D, add(scale(s, Y), scale(1-s, U)))
    assert mul(X, C) == mul(D, add(scale(s, Y), scale(1-s, U)))

    def cube(A):
        return tr(mul(A, A, A))

    def J(b):
        return ((tr(mul(C, Y, star(C)))+b*tr(mul(X, C, star(C))))/(1+b)
                -(b*cube(X)+cube(Y))/(3*(1+b)))

    def E(b, neg, v, probs, slopes, mats):
        return (J(b)+(1+neg)*sum(p*(z*((cube(X)+2*cube(N))/3-tr(mul(X, N, N)))
                                     +2*(cube(N)+cube(Y))/3-2*tr(mul(star(C), N, Y)))
                                   for p, z, N in zip(probs, slopes, mats))
                +v*KY-neg*(2*(cube(U)+cube(X))/3-2*tr(mul(C, star(D), X))))

    KY = (cube(Y)+2*cube(U))/3-tr(mul(Y, star(D), D))
    parts = [E(b, neg, s*neg, [1], [z], [N]) for b, neg, z, N in zip(aa, nn, zs, Ns)]
    total = E(a, n, n*sig, pi, zs, Ns)
    assert min(parts) > 0 and KY > 0
    assert total == sum(w*e for w, e in zip(weights, parts))+n*(sig-s)*KY
    print("common negative trial", "a", a, "Z", Z, "slopes", *zs,
          "sigma", sig, "s", s, "J+slots", total, "surplus", n*(sig-s)*KY)


if __name__ == "__main__":
    capped_endpoint()
    matrix_anchor()
    print("PASS: two exact L08n regressions only.")

