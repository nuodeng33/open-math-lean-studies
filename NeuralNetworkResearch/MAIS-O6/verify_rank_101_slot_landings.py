"""Exact fits and Jacobian ranks for two MAIS O6 slot landings."""

from functools import cache

from sympy import Poly, QQ, Symbol, cyclotomic_poly
from sympy.polys.matrices import DomainMatrix


ORDER = 5
PHASE_ORDER = 40
phase = Symbol("phase")
FIELD = QQ.alg_field_from_poly(Poly(cyclotomic_poly(PHASE_ORDER, phase), phase), alias="w")
ZERO, ONE = FIELD.zero, FIELD.one
POWERS = tuple(FIELD.unit**j for j in range(PHASE_ORDER))


def root(exponent):
    return POWERS[exponent % PHASE_ORDER]


def cosine(exponent):
    return (root(exponent) + root(-exponent)) / FIELD.convert(2)


def sine(exponent):
    return (root(exponent) - root(-exponent)) / (FIELD.convert(2) * root(10))


@cache
def table(frequency, phase_index):
    return tuple(cosine(8 * frequency * a + phase_index) for a in range(ORDER))


def scale(values, factor):
    return tuple(factor * value for value in values)


def witness(third_ratio, phase_a, phase_b, other_axis, offset, extra_weight):
    """Phase arguments count steps of pi/20; all ratios except the third are one."""
    left_a = table(1, phase_a)
    left_q = table(1, phase_a + 10)
    left_h = table(1, phase_a + 5)
    diagonal_a, off_diagonal_a = (
        tuple(trig(-8 * c - 2 * phase_a) / FIELD.convert(5) for c in range(ORDER))
        for trig in (cosine, sine)
    )
    doubled_line = scale(off_diagonal_a, FIELD.convert(2 * third_ratio))
    half_difference = scale(doubled_line, FIELD.convert(third_ratio) / FIELD.convert(2))
    first_a = tuple(c - e for c, e in zip(diagonal_a, half_difference, strict=True))
    second_a = tuple(c + e for c, e in zip(diagonal_a, half_difference, strict=True))

    z = table(2, phase_b)
    w = table(2, phase_b + 10)
    m = table(2, phase_b + other_axis)
    n = table(2, phase_b + other_axis + 10)
    diagonal_b, off_diagonal_b = (
        tuple(trig(-16 * c - 2 * phase_b) / FIELD.convert(5) for c in range(ORDER))
        for trig in (cosine, sine)
    )
    other_readout = scale(off_diagonal_b, sine(2 * other_axis))
    extra_readout = scale(doubled_line, extra_weight)
    z_readout = tuple(s - e for s, e in zip(diagonal_b, extra_readout, strict=True))
    extra_input = tuple(value + offset / FIELD.convert(2) for value in z)
    constant_input = (ONE / FIELD.convert(2),) * ORDER
    constant_readout = tuple(
        ONE / FIELD.convert(5) - FIELD.convert(2) * (a + s + t)
        - (ONE + extra_weight * offset**2) * e
        for a, s, t, e in zip(diagonal_a, diagonal_b, other_readout, doubled_line, strict=True)
    )

    return (
        (left_a, left_a, first_a),
        (left_q, scale(left_q, -ONE), second_a),
        (left_h, scale(left_h, FIELD.convert(third_ratio)), doubled_line),
        (z, z, z_readout),
        (w, scale(w, -ONE), diagonal_b),
        (m, m, other_readout),
        (n, scale(n, -ONE), other_readout),
        (extra_input, extra_input, extra_readout),
        (constant_input, constant_input, constant_readout),
    )


def check_grid(units):
    for a in range(ORDER):
        for b in range(ORDER):
            scores_squared = tuple((left[a] + right[b])**2 for left, right, _ in units)
            for c in range(ORDER):
                value = sum(
                    (square * readout[c]
                     for square, (_, _, readout) in zip(scores_squared, units, strict=True)),
                    ZERO,
                )
                assert value == (ONE if (a + b) % ORDER == c else ZERO)


def fourier(values):
    return tuple(
        sum((value * root(-8 * a * k) for a, value in enumerate(values)), ZERO)
        / FIELD.convert(ORDER)
        for k in range(ORDER)
    )


def jacobian(units):
    """Use the invertible Fourier basis on inputs, outputs, and residuals."""
    rows = {}

    def entry(c, a, b, column, value):
        if value:
            rows.setdefault((c * ORDER + a) * ORDER + b, {})[column] = value

    for unit_index, (left, right, readout) in enumerate(units):
        left, right, readout = map(fourier, (left, right, readout))
        form = {(0, 0): left[0] + right[0]}
        form.update({(a, 0): left[a] for a in range(1, ORDER) if left[a]})
        form.update({(0, b): right[b] for b in range(1, ORDER) if right[b]})
        square = {}
        for (a, b), v in form.items():
            for (c, d), w in form.items():
                index = ((a + c) % ORDER, (b + d) % ORDER)
                square[index] = square.get(index, ZERO) + v * w

        offset = unit_index * 3 * ORDER
        for k in range(ORDER):
            for (a, b), value in square.items():
                entry(k, a, b, offset + k, value)
            for c, output in enumerate(readout):
                if output:
                    doubled_output = FIELD.convert(2) * output
                    for (a, b), value in form.items():
                        scaled = doubled_output * value
                        entry(c, (a + k) % ORDER, b, offset + ORDER + k, scaled)
                        entry(c, a, (b + k) % ORDER, offset + 2 * ORDER + k, scaled)
    return DomainMatrix(rows, (ORDER**3, len(units) * 3 * ORDER), FIELD)


def verify():
    sqrt_two = root(5) + root(-5)
    examples = (
        (witness(-1, -3, -1, 15, ONE, -sqrt_two / FIELD.convert(4)),
         FIELD.convert(QQ(963, 20)) - sqrt_two / FIELD.convert(5), "963/20 - sqrt(2)/5"),
        (witness(1, -5, 5, 5, -sqrt_two / FIELD.convert(2), ONE / FIELD.convert(2)),
         FIELD.convert(QQ(1887, 40)), "1887/40"),
    )
    assert QQ(963, 20) < 49 and QQ(1887, 40) < 49
    for index, (units, expected_norm, norm_text) in enumerate(examples, 1):
        check_grid(units)
        squared_norm = sum((value**2 for unit in units for table_values in unit
                            for value in table_values), ZERO)
        assert squared_norm == expected_norm
        derivative = jacobian(units)
        assert derivative.shape == (125, 135)
        rank = derivative.rank()
        assert rank == 101
        print(f"Case {index}: 125 exact equalities, squared norm {norm_text} < 49, rank {rank}")


if __name__ == "__main__":
    verify()
