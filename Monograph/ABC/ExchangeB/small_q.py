"""Exact polynomial identities for SMALL_Q, over the rationals.

Run with Python 3.10+ and python-flint 0.9.0. None of the checks below
asserts exhaustion of valuations or counts points on a normalization.
"""

from bounded_zero import (
    A, B, C, K0, L, M, R, a, b, check, d0, db, div, e, f, g,
    h, j, k, l, minor3, mul, mu, names, neg, p0, plus, proj, q,
    r1, r2, r3, r4, r5, r6, reduce_E, sc, t, u, u1, u2, v, v1, v2,
    v4, w, z,
)

Z = d0
U = [z, u1, u2]
T = plus(L, sc(Z, U))
Q = q*Z
delta = q*Q
P = [p0, v1, v2, z, v4]


def check_displacement():
    # M here stands for the regular part B_0, so Q times the full
    # twelve is Q B_0 + q.  Separate the d P and lambda b P terms in E.
    qm = plus(sc(Q, M), [q])
    qn = plus(sc(delta, C), T, [b])
    original = plus(mul(C, qm, qm), neg(mul(C, qn, qn)),
                    mul(M, P), sc(t, mul(qn, P)),
                    sc(Q**2, plus(neg(mul(C, M, M)), sc(q**2, mul(C, C, C)),
                                  sc(2, mul(C, C, U)))))
    candidate = plus(mul(plus(M, sc(t*delta, C)), P),
                     neg(mul(C, T, T)), sc(-2*b, mul(C, T)),
                     sc(-2*delta*b, mul(C, C)), sc(t, mul(T, P)),
                     sc(2*delta, mul(C, plus(sc(a, C), R))))
    difference = plus(original, neg(candidate), sc(b*b-q*q, C))
    check(not reduce_E(difference), "C2")
    check(not any(plus(difference, sc(-t*b, P))), "constant correction")
    check(not any(mul(C, plus(sc(a, C), R))[17:]), "above row 16")
    check(mul(C, plus(sc(a, C), R))[15] == 0, "row 15")
    print("C2, projection and omitted high entries verified")


def check_quotient():
    # G is represented by the independent variable Db. Include arbitrary
    # corrections divisible by delta in slots 4, 2, 1.
    positive = plus(L, sc(2*Z, U), sc(2*db, K0), sc(delta, [z, g, f, z, e]))
    v0 = 2*b-a-mu+p0
    whole = plus(positive, [v0])
    expr = plus(mul(plus(M, sc(mu, C)), whole), neg(mul(C, T, T)),
                sc(-2*b, mul(C, T)), sc(-2*db, mul(C, C)),
                sc(2*delta, mul(C, plus(sc(a, C), R))))
    quot, rem = div(expr, C)
    for i in (8, 6, 5, 3):
        leading = -2*(Z**2*u1*u2+db*h) if i == 3 else z
        check((quot[i]-leading) % delta == 0, ("C3", i))
    check(rem[7] == whole[4]*(r3-A*r5-B*r6)+whole[2]*r5+whole[1]*r6, "slot 7")
    check(mul(T, positive)[7] == 0, "tangent correction")
    check(quot[4].derivative(names.index("P0")) == 1, "constant pivot")
    check(not quot[4].subs({"d0": 0, "Db": 0, "P0": 0}), "constant subtraction")
    for i, row, coeff in ((2, r6, u2), (1, r5, u1)):
        check(quot[i].derivative(names.index("b")) == -2*Z*coeff, ("C4 pole", i))
        reduced = quot[i] + 2*Z*b*coeff - row
        for s in ("d0", "Db", "P0"):
            reduced = reduced.subs({s: 0})
        check(not reduced, ("C4 constant", i))
    check(proj(mul(T, positive))[0].derivative(names.index("Db")) == 2*Z*u2,
          "C5 leading tangent")
    check(proj(mul(L, L)) == [u, v, w], "C5 limiting vector")
    check(w+(l-B)*u+(k-A)*v == 2*u*v-h, "C5 compatibility")
    check(j == r3+(l-B)*r6+(k-A)*r5, "C5 seventh slot")
    print("C3-C5 quotient, seventh row, low pole terms and compatibility verified")


def check_invariance():
    residual = [z, r1, r2, z, r4]
    linear = plus(L, [a])
    changed = plus(residual, sc(-3*t/2, linear))

    def high(c, r):
        return plus(mul(c, c, c, linear, linear),
                    sc(2, mul(c, c, plus(mul(linear, r), neg(U)))))

    dif = plus(high(plus(C, [t]), changed), neg(high(C, residual)))
    check(not any(dif[17:]) and not dif[15], "constant change")
    first = proj(mul(residual, L))
    middle = [u2, u1, (B-l)*u2+(A-k)*u1]
    last = [u, v, w]
    matrix = [[val.derivative(names.index(name)) for name in ("R4", "R2", "R1")]
              for val in first]
    check(minor3(matrix) == -h, "C6 linear determinant")
    det = minor3([first, middle, last])
    check(bool(det) and minor3([proj(mul(changed, L)), middle, last]) == det,
          "C6 nonzero invariant")
    print("C6 constant change and nontrivial invariant determinant verified")


if __name__ == "__main__":
    check_displacement()
    check_quotient()
    check_invariance()
