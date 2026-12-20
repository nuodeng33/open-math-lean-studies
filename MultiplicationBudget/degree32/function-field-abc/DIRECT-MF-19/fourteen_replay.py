"""Numerical cross-check for FOURTEEN.md from six original products.

Requires Python 3.10+ and mpmath (tested with 1.3.0). Run
    python -B fourteen_replay.py
The first tests use 145 decimal places and both signs of tau and D_star.
The second tests use 180 decimal places and both signs of I/tau at D_star=0.
No project module is imported. This checks finite examples, independently
of the exact polynomial identities and the implicit-function proof.
"""

import mpmath as mp

SIZE = 33
FREE = {0, 1, 2, 4}
ACTIVE = [i for i in range(31) if i not in FREE]
LOW_M = (8, 6, 5, 4, 3, 2, 1, 0)


def rational(numerator, denominator=1):
    return mp.mpf(numerator) / denominator


def polynomial(*coefficients):
    return list(coefficients) + [mp.mpf(0)] * (SIZE - len(coefficients))


def monomial(i):
    return polynomial(*([0] * i + [1]))


def add(*terms):
    return [sum(values) for values in zip(*terms)]


def scale(c, p):
    return [c * value for value in p]


def subtract(p, q):
    return [x - y for x, y in zip(p, q)]


def multiply(p, q):
    result = polynomial()
    for i, x in enumerate(p):
        if x:
            for j in range(SIZE - i):
                if q[j]:
                    result[i + j] += x * q[j]
    return result


def divide(p, monic):
    remainder = p.copy()
    quotient = polynomial()
    degree = max(i for i, value in enumerate(monic) if value)
    assert monic[degree] == 1
    for shift in range(SIZE - degree - 1, -1, -1):
        coefficient = remainder[shift + degree]
        if coefficient:
            quotient[shift] = coefficient
            for j in range(degree + 1):
                remainder[shift + j] -= coefficient * monic[j]
    return quotient, remainder


def free_part(p):
    return [value if i in FREE else 0 for i, value in enumerate(p)]


def check_support(p, allowed):
    error = max(abs(x) for i, x in enumerate(p) if i not in allowed)
    assert error < mp.mpf("1e-99"), (allowed, error)


def original_map(params):
    """The 27 ordered A coordinates from J14, with free readout suppressed."""
    A, B, chi, d, f, t6, t5, t3, a, b, omega, alpha = params[:12]
    C = add(monomial(8), scale(A, monomial(6)), scale(B, monomial(5)),
            scale(chi, monomial(3)))
    t7 = chi + A * f + B * d - 2 * A * B
    T = add(monomial(12), scale(d, monomial(10)), scale(f, monomial(9)),
            scale(t7, monomial(7)), scale(t6, monomial(6)),
            scale(t5, monomial(5)), scale(t3, monomial(3)))
    e = add(monomial(4), scale(a, monomial(2)), scale(b, monomial(1)))
    low = add(*(scale(value, monomial(i)) for i, value in zip(LOW_M, params[12:20])))
    M = add(multiply(add(T, scale(omega, C)), e), scale(alpha, T), low)
    q, j, n4, n2, n1, r12, r8 = params[20:]
    N = add(scale(q, T), scale(j, C), scale(n4, monomial(4)),
            scale(n2, monomial(2)), scale(n1, monomial(1)))
    output = add(multiply(add(M, N), subtract(M, N)), scale(r12, T), scale(r8, C))
    return [output[i] for i in ACTIVE]


def original_jacobian(params):
    # With the other 26 inputs fixed, M and N are affine in each single
    # coordinate. The output is at most quadratic, so the centered
    # step-one difference gives its derivative without truncation error.
    matrix = mp.matrix(27)
    for j in range(27):
        left, right = params.copy(), params.copy()
        left[j] -= 1
        right[j] += 1
        for i, (a, b) in enumerate(zip(original_map(left), original_map(right))):
            matrix[i, j] = (b - a) / 2
    return mp.det(matrix)


def replay_products(t, target, S, K, a, b, L, k, U, W, small, D0, Z, P, m, C):
    """Recover the six literal products. Every purported free correction is checked."""
    flag = add(Z, scale(k / (2 * U * W), small))
    omega = D0[8] - L - 2 * U * W / k
    T = add(D0, scale(-D0[8], Z), scale(-omega, subtract(flag, Z)))
    M, N = add(S, scale(K, m)), scale(mp.sqrt(K), P)

    x2 = multiply(monomial(1), monomial(1))
    x4 = multiply(x2, x2)
    A, B, chi = flag[6], flag[5], flag[3]
    z = A * B / 4 - chi / 2
    left = add(x4, scale(A / 2 + 1, x2), scale(B / 2 + z, monomial(1)))
    right = add(x4, scale(A / 2 - 1, x2), scale(B / 2 - z, monomial(1)))
    third = multiply(left, right)
    correction = subtract(flag, third)
    check_support(correction, FREE)
    flag = add(third, free_part(correction))

    def next_product(prefix, i, j, low):
        quartic = add(x4, scale(i, x2), scale(j, monomial(1)))
        guard = chi - A * j - B * i + 2 * i * j
        w = subtract(low, scale(low[8], flag))
        p4 = (j * w[6] + i * w[5] - w[3]) / guard
        p = add(scale(p4, x4), scale(w[6] - (i - A) * p4, x2),
                scale(w[5] - (j - B) * p4, monomial(1)))
        shift = scale(low[8] - p4, flag)
        correction = subtract(subtract(low, multiply(p, quartic)), shift)
        check_support(correction, FREE)
        return add(multiply(add(prefix, p), quartic), shift, free_part(correction)), guard

    d, f = S[14] - a, S[13] - b
    quartic = add(x4, scale(d - A, x2), scale(f - B, monomial(1)))
    fourth, first_guard = next_product(flag, d - A, f - B, subtract(T, multiply(flag, quartic)))
    prefix = add(fourth, scale(omega, flag))
    e = add(x4, scale(a, x2), scale(b, monomial(1)))
    alpha = D0[8] - omega
    low = subtract(subtract(M, multiply(prefix, e)), scale(alpha, fourth))
    check_support(low, set(LOW_M))
    fifth, second_guard = next_product(prefix, a, b, low)
    fifth = add(fifth, scale(alpha, fourth))

    q = mp.sqrt(K)
    j = q * (D0[8] - L)
    n_low = subtract(N, add(scale(q, fourth), scale(j, flag)))
    check_support(n_low, {1, 2, 4})
    n = add(scale(q, fourth), scale(j, flag), free_part(n_low))
    r12, r8 = K * C[12], K * C[8]
    params = [A, B, chi, fourth[10], fourth[9], fourth[6], fourth[5],
              fourth[3], a, b, omega, alpha] + [low[h] for h in LOW_M]
    params += [q, j, n_low[4], n_low[2], n_low[1], r12, r8]
    determinant = original_jacobian(params)
    assert abs(determinant) > mp.mpf("1e-260")
    assert min(abs(first_guard), abs(second_guard)) > mp.mpf("1e-4")
    errors = []
    for order in (1, -1):
        signed = scale(order, n)
        sixth = multiply(add(fifth, signed), subtract(fifth, signed))
        output = add(sixth, scale(r12, fourth), scale(r8, flag))
        unscaled = [value * t ** (i - 32) for i, value in enumerate(output)]
        residual = subtract(target, unscaled)
        error = max(abs(x) for x in subtract(residual, free_part(residual)))
        assert error < mp.mpf("1e-100")
        errors.append(error)
    assert q > 0  # Swapping the last factors changes this input to -q.
    return first_guard, second_guard, max(errors), determinant


def fixture(tau, side, branch, *, second_order=False):
    bar_s = polynomial(*[rational((-1) ** i * (i + 1), 23) for i in range(15)], 0, 1)
    bar_s[14] = 99
    ratio = polynomial(*[rational(i - 6, 11) for i in range(16)])
    ratio[15], ratio[13] = 1, rational(1171, 12)
    quartic = rational(11520 + 75264 + 77480 - 105968 + 24869, 96)
    ratio[11] = 3 * bar_s[12] / 4 + quartic - 2 * side
    transverse = side * rational(4, 10**6)
    if second_order:
        assert side == branch and abs(tau) == 10**6
        bar_s = add(monomial(16), scale(-45, monomial(14)))
        ratio = add(monomial(15), scale(rational(-565, 12), monomial(13)),
                    scale(rational(-58915, 96), monomial(11)))
        theta0 = mp.sign(tau) * rational(1, 10**7)
        initial_d = theta0 * branch * rational(1031209387085, 369792)
        transverse = tau * theta0 * initial_d
    remainder = scale(tau, ratio)
    remainder[14] = transverse
    target = add(multiply(bar_s, bar_s), remainder)

    def chart(w0, u0, r3, u, v, a0, D, replay=False):
        theta = transverse / (tau * D)
        t = mp.sign(theta) * mp.root(abs(theta), 3)
        a, b, L, G = t*t*a0, 1, t*u, 1/(t*v)
        U, W, r = t**3*u0, t*w0, 4 + t**3*r3
        K = t**17 * tau / r
        S = [bar_s[i] * t**(16-i) if i <= 16 else 0 for i in range(SIZE)]
        B = [r * ratio[i] * t**(15-i) if i <= 15 else 0 for i in range(SIZE)]
        B[14] = r * t**4 * D
        e = add(monomial(4), scale(a, monomial(2)), monomial(1))
        e2 = multiply(e, e)
        D0 = divide(S, e)[0]
        D0 = subtract(D0, free_part(D0))
        Z, rem = divide(S, e2)
        Z = subtract(Z, free_part(Z))
        p, q = S[14] - 4 * a, S[13] - 4
        ell = divide(S, multiply(e, e2))[1][11] * L - rem[7] / 2 - r / 2
        h, k = ell + b*U + a*W, ell - q*U - p*W
        small = add(scale(U, monomial(6)), scale(W, monomial(5)), scale(h, monomial(3)))
        F = add(D0, scale(-L, Z), small)
        quotient, rem = divide(multiply(F, F), S)
        m = add(scale(rational(1, 2), quotient), scale(G - K / 8, monomial(0)))
        c2 = a*G + K*p/8 - (rem[14] + B[14])/2
        c1 = b*G + K*q/8 - (rem[13] + B[13])/2
        P = add(F, scale(G, monomial(4)), scale(c2, monomial(2)), scale(c1, monomial(1)))
        C = add(B, multiply(P, P), scale(-2, multiply(S, m)), scale(-K, multiply(m, m)))
        if replay:
            result = replay_products(t, target, S, K, a, b, L, k, U, W, small, D0, Z, P, m, C)
            return (t, G, D, *result)
        pi = subtract(C, scale(C[12], D0))
        low = subtract(pi, scale(pi[8], Z))
        rows = (C[11], pi[10], pi[9], pi[7]-2*b*pi[10]-2*a*pi[9],
                2*W*low[6]-(pi[8]+L*C[12])*k-2*U*W*C[12],
                2*(U*low[5]-W*low[6]), 2*(W*low[3]-h*low[5]))
        poles = (0, 1, 1, 1, 2, 2, 2)
        weights = (4, 3, 1, 3, 3, 3, 3)
        return [value*(t*v)**pole/t**weight for value, pole, weight in zip(rows, poles, weights)]

    v = mp.mpf(branch)
    u = -3*v if second_order else v
    P, Q = bar_s[14], ratio[13]
    a0 = 10*u*u + rational(73, 3)*u*v - rational(149, 12)*v*v
    u0 = 5*v*v*(2*u-v)/12
    r3 = (-3*bar_s[13]-6*P*u+17*P*v-12*Q*v+28*u*u*v-6*u*v*v+24*u*a0-24*v*a0)
    start = (-v/2, u0, r3, u, v, a0, initial_d if second_order else mp.mpf(side*2))
    root = mp.findroot(chart, start, tol=mp.mpf("1e-120"), maxsteps=30)
    return chart(*root, replay=True)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    mp.mp.dps = 145
    print("tau D* branch | t G D guard1 guard2 max_error det_J14")
    for tau in (2, -2):
        for side in (1, -1):
            first, second = (fixture(tau, side, branch) for branch in (1, -1))
            assert first[1] * second[1] < 0 and first[-1] * second[-1] < 0
            for branch, result in ((1, first), (-1, second)):
                # FOURTEEN-JUMP (4). For this fixture u=v=branch and
                # 256*u**2-4*u*v+359*v**2 = 611 at the center.
                # The raw Jacobian is the scaled one divided by t**160.
                t, det = result[0], result[-1]
                theta = t**3
                q_lead = mp.sqrt(theta**3*tau/4)
                scaled_j = theta**12 * det / (t**160 * 2**17 * q_lead)
                expected = rational(-611*2*side*tau**7, 16*branch)
                assert abs(scaled_j/expected - 1) < rational(1, 300)
                print(tau, 2*side, branch, "|", *(mp.nstr(x, 9) for x in result))
    print("4 targets, 8 regular branches checked numerically, 16 ordered six-product evaluations.")
    mp.mp.dps = 180
    print("Second order at D*=0: tau sign(I/tau) | t G D guard1 guard2 max_error det_J14")
    for tau in (10**6, -10**6):
        for direction in (1, -1):
            result = fixture(tau, direction, direction, second_order=True)
            assert abs(result[0]**3 * 10**7 - mp.sign(tau)) < mp.mpf("0.001")
            print(tau, direction, "|", *(mp.nstr(x, 9) for x in result))
    print("4 second-order targets, 8 more ordered six-product evaluations.")


if __name__ == "__main__":
    main()
