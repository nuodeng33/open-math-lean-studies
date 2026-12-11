"""Replay the exact Bernstein signs used by the dense padding moment-ratio lemma."""

from math import prod
from sympy import Add, Poly, cancel, expand, factor, symbols


def simplex_certificate(polynomial, variables, last):
    poly = Poly(polynomial, *variables)
    order = poly.total_degree()
    total = sum(variables) + last
    homogeneous = Poly(Add(*[
        coefficient * prod(variable**power for variable, power in zip(variables, powers)) * total ** (order - sum(powers))
        for powers, coefficient in poly.terms()
    ]), *variables, last)
    assert all(coefficient >= 0 for coefficient in homogeneous.coeffs())
    return order, len(homogeneous.coeffs())


def check_two_largest():
    x, y, s, t, u = symbols("x y s t u")
    for degree in (4, 5):
        for inside in (True, False):
            def endpoints(k):
                low = (x - y) ** k if inside else 0
                low_derivative = (x - y) ** (k - 1) if inside else 0
                integral = 1 - (1 - y) ** k - x**k + low
                derivative = k * (x * (1 - (1 - y) ** (k - 1)) + x ** (k - 1) - low_derivative)
                return integral, derivative

            denominator, denominator_derivative = endpoints(degree)
            numerator, numerator_derivative = endpoints(degree + 1)
            polynomial = numerator_derivative * denominator - numerator * denominator_derivative
            positive_factor = y**2 * (1 - x) ** 3 if inside else x
            reduced = cancel(polynomial / positive_factor)
            vertex_x, vertex_y = (s + t / 2, t / 2) if inside else (t / 2, s + t / 2)
            triangle = reduced.subs({x: vertex_x, y: vertex_y}, simultaneous=True)
            order, terms = simplex_certificate(triangle, (s, t), u)
            side = "x>=y" if inside else "x<=y"
            print(f"n={degree}, {side}: degree {order}, {terms} nonzero coefficients")


def check_smallest():
    x = symbols("x")
    for n in (4, 5):
        polynomial = (
            x * (1 - x ** (n + 1)) * (1 - x**n)
            - (x*x - x + 2) * (n*x**(n-1) - (n+1)*x**n + x**(2*n))
        )
        if n == 4:
            expected = x * (1 - x) ** 4 * (x**4 + 2*x**3 + 2*x**2 + 4*x + 1)
        else:
            expected = x * (1 - x) ** 3 * (2*x**4 - x**7 - x**6 + 6*x**2 + 3*x + 1)
        assert expand(polynomial - expected) == 0
        print(f"n={n}, increasing the smallest coefficient: {factor(polynomial)}")


def check_two_largest_lower_threshold():
    b, c, t, s, u, v, w = symbols("b c t s u v w")
    ranges = (
        (True, False, c*c*(1-b)**3, {b:s+u/2+v/3, c:u/2+2*v/3, t:v/3}),
        (False, False, 1, {b:s/2+v/3, c:s/2+u+2*v/3, t:v/3}),
        (False, True, b, {b:s/3, c:2*s/3+u+v, t:s/3+v/2}),
    )
    d, lower, extra = 1+t, b+t, t-b
    for n in (4, 5):
        for i, (lower_active, extra_active, factor_positive, vertices) in enumerate(ranges):
            def endpoints(k):
                p = (lower-c)**k if lower_active else 0
                p_prime = (lower-c)**(k-1) if lower_active else 0
                q = extra**k if extra_active else 0
                q_prime = extra**(k-1) if extra_active else 0
                denominator = d**k-(d-c)**k-lower**k+p-q
                derivative = k*(b*(d**(k-1)-(d-c)**(k-1))+lower**(k-1)-p_prime-q_prime)
                return denominator, derivative

            D, E = endpoints(n)
            N, K = endpoints(n+1)
            reduced = cancel((K*D-E*N)/factor_positive)
            polynomial = reduced.subs(vertices, simultaneous=True)
            order, terms = simplex_certificate(polynomial, (s, u, v), w)
            print(f"n={n}, lower-threshold tetrahedron {i+1}: degree {order}, {terms} nonzero coefficients")


def check_smallest_lower_threshold():
    c, t, x, y, z = symbols("c t x y z")
    d, lower = 1+t, 1+t-c
    for n in (4, 5):
        def endpoints(k):
            return d**k-lower**k-2*t**k, k*((1-c)*d**(k-1)+(1+c)*lower**(k-1)-2*t**(k-1))

        D, E = endpoints(n)
        N, K = endpoints(n+1)
        reduced = cancel((K*D-E*N)/(1-c))
        polynomial = reduced.subs({c:x+y,t:y/2}, simultaneous=True)
        order, terms = simplex_certificate(polynomial, (x, y), z)
        print(f"n={n}, lower-threshold smallest coefficient: degree {order}, {terms} nonzero coefficients")


if __name__ == "__main__":
    check_two_largest()
    check_smallest()
    check_two_largest_lower_threshold()
    check_smallest_lower_threshold()
