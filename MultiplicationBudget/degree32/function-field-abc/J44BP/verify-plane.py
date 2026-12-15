"""Exact checks for the two deformations of Y = M^2 - N^2 mod E.
Requires SymPy. --cross additionally uses python-flint for independent
original-gate reconstruction and the 24-slot differential.
"""
import argparse
import random

import sympy as S

if not __debug__:
    raise RuntimeError("requires assertions")


def equal(a, b):
    assert S.simplify(a - b) == 0, (a, b)


def verify_limits():
    # All substitutions are made in the unscaled rows of J44BO (6).
    t, beta, x, y, z, j, h = S.symbols("t beta x y z j h")
    m12, m10, m9, m7, n6, n5, n3 = S.symbols("m12 m10 m9 m7 n6 n5 n3")
    C, p = S.symbols("C p")
    for e in (1, 2):
        a, b = 1/t, beta/t**e
        d, f = x - a, y - b
        g = z - a*f - b*d
        q = h/g
        m = m12 - a*d
        H6, H5 = m10 - b*f - d*m, m9 - a*g - f*m
        H3 = m7 - g*m - a*H5 - b*H6
        A0, B0, D0 = x - 2*a, y - 2*b, z - 2*a*y - 2*b*x + 6*a*b
        u, w, r = n6 - q*H6 - j*A0, n5 - q*H5 - j*B0, n3 - q*H3 - j*D0
        raw = [g/(a*b), u/a, w/b, r/(a*b), q*d/t, q*f/t, q/t]
        rows = []
        for row in raw:
            num, den = S.fraction(S.cancel(row))
            assert den.subs(t, 0) != 0
            rows.append(S.cancel(num.subs(t, 0)/den.subs(t, 0)))
        U, V, R = rows[1:4]
        D = R + 3*(U + V)
        A, B = -2 + D/(2*V), -2 + D/(2*U)
        W = 2 + A + B + 2*A*B
        b0 = 2*j*C/h if e == 2 else h/(2*j*p)
        vals = [S.cancel(v.subs(beta, b0)) for v in rows + [A, B, W]]
        if e == 2:
            wanted = [2, j*(2-C), 2*j, j*(C-6), 0, -h/2, 0,
                      -(1+C)/2, (C-1)/(2-C), (C**2+3*C-6)/(2*(C-2))]
            for root in S.solve(C**2 + 3*C - 6, C):
                ratio = S.simplify((vals[7]/(b0*vals[8])).subs(C, root))
                equal((2*j*ratio/h + S.Rational(1, 2))**2, S.Rational(33, 36))
            assert len({S.simplify((vals[7]/(b0*vals[8])).subs(C, root))
                        for root in S.solve(C**2 + 3*C - 6, C)}) == 2
        else:
            wanted = [2, j*(2-p), j*(2+p), j*(2*p-6), -p*j, -h/2, 0,
                      -(1+p)/(2+p), (3*p-1)/(2-p), 2*(2*p*p-3)/(p*p-4)]
            equal((vals[8]+5*vals[7]).subs(p, S.sqrt(6)/2), 0)
            equal((vals[8]+5*vals[7]).subs(p, -S.sqrt(6)/2), 0)
        for val, rhs in zip(vals, wanted):
            equal(val, rhs)
        print(f"e={e} limits, numerator regularity and slope checks passed")
    L = S.Symbol("L")
    eq = L*(C*C+3*C-6) - 2*(1-C)
    equal(S.discriminant(eq, C), 33*L**2 + 20*L + 4)
    assert S.discriminant(S.discriminant(eq, C), L) == -128
    assert S.factor(eq.subs(L, -S.Rational(1, 3))) == -C*(C-3)/3
    equal(eq.subs(L, -S.Rational(1, 2)), -(C-2)*(C+1)/2)
    print("all real angular values covered")


def cross():
    from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mat as Mat
    X = Poly([0, 1])
    rng = random.Random(20261215)
    rnd = lambda: Q(rng.randrange(-11, 12), rng.randrange(1, 9))
    def reduce(F, H):
        return [(F - F[8]*H)[i] for i in (6, 5, 3)]
    def solve_U(F, H, L):
        Z = [X, X**2, X**4]
        T = Mat([reduce(v*L, H) for v in Z]).transpose()
        if not T.det():
            return None
        q = T.solve(Mat([[v] for v in reduce(F, H)]))
        return sum(v*q[i, 0] for i, v in enumerate(Z))
    def moments(F, N):
        r = F % N
        for _ in range(5):
            yield r[7]/N[8]
            r = (X*r) % N
    gates, rank = 0, 0
    for _ in range(36):
        M = X**16 + Poly([rnd() for _ in range(15)])
        N = Poly([rnd() for _ in range(9)])
        j, h = N[8], N[7]
        if not j*h:
            continue
        m0, m1, m2, m3, m4 = moments(M, N)
        i = list(range(7, 31))
        cols = [2*M*X**k for k in range(15)] + [-2*N*X**k for k in range(9)]
        J = Mat([[v[k] for v in cols] for k in i])
        assert bool(J.det()) == bool(m0)
        if not m0:
            continue
        P = Mat([[m2, m3], [m3, m4]]) - Mat([[m1], [m2]])*Mat([[m1, m2]])/m0
        L = Mat([[j, 0], [h, j]])
        expected = 2*L*P*L.transpose()
        for l in range(2):
            F = -2*N*X**(9+l)
            b = J.solve(Mat([[-F[k]] for k in i]))
            d = F + sum(v*b[z, 0] for z, v in enumerate(cols))
            assert not any(d[k] for k in i)
            assert [d[6], d[5]] == [expected[0, l], expected[1, l]]
        rank += 1
        a, b, mu = rnd(), rnd(), rnd()
        x, y, z = M[14], M[13], M[11]
        d, f = x-a, y-b
        g = z-a*f-b*d
        if not g:
            continue
        q = h/g
        N1 = N + q*(X**12 + d*X**10 + f*X**9)
        Ap, Bp, Cp = x-2*a, y-2*b, z-2*a*y-2*b*x+6*a*b
        m = M[12]-a*d
        H6, H5 = M[10]-b*f-d*m, M[9]-a*g-f*m
        H3 = M[7]-g*m-a*H5-b*H6
        u, w, r = N[6]-q*H6-j*Ap, N[5]-q*H5-j*Bp, N[3]-q*H3-j*Cp
        D = r-(y-3*b)*u-(x-3*a)*w
        if not u*w*D:
            continue
        A, B = Ap + D/(2*w), Bp + D/(2*u)
        C = g - A*f - B*d + 2*A*B
        nu = (j - 2*u*w/D)/q
        H = X**8 + A*X**6 + B*X**5 + C*X**3
        # Gates 1 and 2 give X^2 and X^4. Gate 3 gives H modulo E.
        c = Q(1) if A != 2 else Q(0)
        l = (C-c*B)/(A-2*c)
        H3raw = (X**4+c*X**2+l*X)*(X**4+(A-c)*X**2+(B-l)*X)
        assert all((H3raw-H)[k] == 0 for k in (8,7,6,5,3))
        T = (X**12+d*X**10+f*X**9+g*X**7
             +(H6-nu*(A-Ap))*X**6+(H5-nu*(B-Bp))*X**5+(H3-nu*(C-Cp))*X**3)
        L, e = X**4+(d-A)*X**2+(f-B)*X, X**4+a*X**2+b*X
        U = solve_U(T-H*L, H, L)
        Z = M - (T+nu*H)*e - (m-nu)*T
        V = solve_U(Z, H, e)
        if U is None or V is None:
            continue
        gate4 = (H+U)*L
        gate5 = (T+nu*H+V)*e
        def in_E(F):
            assert F == sum(F[k]*X**k for k in (4,2,1,0))
        in_E(T-gate4-(T-gate4)[8]*H)
        in_E(M-gate5-(m-nu)*T-(M-gate5)[8]*H)
        in_E(N1-q*T-j*H)
        assert (M-N1)*(M+N1)+mu*H == M**2-N1**2+mu*H
        gates += 1
    assert min(rank, gates) >= 20
    print("rational differential checks", rank, "six-gate checks", gates)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--cross", action="store_true")
    verify_limits()
    if parser.parse_args().cross:
        cross()
