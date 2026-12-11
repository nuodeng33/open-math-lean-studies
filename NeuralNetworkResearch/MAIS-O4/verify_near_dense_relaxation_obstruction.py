"""Verify a positive-sparsity obstruction to independent amplitude profiling."""

from fractions import Fraction as Q

from verify_equilateral_tangent_slab import (
    Interval, center_models, moving_reference, row_moments,
)


def row_gain(q, u, v, centered_bias):
    """Squared-cross-moment gain after independently profiling the amplitude."""
    mean = q / 2
    variance = q / 3 - mean**2
    bias = centered_bias + mean * (u + v)
    excess = u + v - bias
    assert 0 < bias < u + v < bias + 1

    def clipped_moment(degree):
        u_tail, v_tail = max(0, u - bias), max(0, v - bias)
        both = (excess**(degree + 2) - u_tail**(degree + 2) - v_tail**(degree + 2))
        both /= (degree + 1) * (degree + 2) * u * v
        single = (u_tail**(degree + 1) / u + v_tail**(degree + 1) / v) / (degree + 1)
        return q**2 * both + q * (1 - q) * single

    tail2, tail3 = clipped_moment(2), clipped_moment(3)
    cross = q / 3 + mean * centered_bias + q * tail3 / 6
    square = variance * (1 + u**2 + v**2) + (mean + centered_bias)**2
    square -= q * tail3 / 3 + (1 - q) * tail2
    assert square > 0
    return cross**2 / square


def main():
    q, t, h = Q(99999, 100000), Q(821, 500), Q(-39, 20000)
    denominator = t * t + 2
    a = 2 * (1 + h) / denominator
    b = t * t * (1 + h) / (2 * denominator) + (1 - h) / 2
    g = t * (1 + h) / denominator
    j = (1 - h) / 2 - t * t * (1 + h) / (2 * denominator)
    # The null vector is (t,1,1), and the antisymmetric eigenvalue is b+j.
    # The remaining eigenvalue is the trace minus b+j.
    assert a*t - 2*g == b - j - g*t == 0
    assert b+j == 1-h > 0 and a+b-j == 1+h > 0
    assert g > 0 and j > 0
    cap = Q(5, 8)
    assert g**2 < cap**2 * a * b and j**2 < cap**2 * b**2

    first = row_gain(q, g/a, g/a, Q(1683062946268579, 2500000000000000))
    second = row_gain(q, g/b, j/b, Q(123168850248883, 1000000000000000))
    stationary, model = center_models(*row_moments(True, True), True)
    _, reference, _, _, _ = moving_reference(
        Interval.point(q), {True: stationary}, {True: model}, (Q(1, 2), Q(1)),
    )
    excess = first + 2 * second - 3 * reference.hi
    bound = Q(43, 2000000000)
    assert excess > bound
    print(f"At q={q}, the independent-amplitude gain excess exceeds {bound}")


if __name__ == "__main__":
    main()
