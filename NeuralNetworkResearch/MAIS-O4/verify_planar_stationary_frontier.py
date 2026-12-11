"""Exact checks for the planar gap charts and one stationary face."""

import sympy as s

from verify_stationary_gram import row_chart


R = s.Rational


def gap_product(gaps):
    real, imag = s.S.One, s.S.Zero
    for gap in gaps:
        real, imag = s.expand(real - gap * imag), s.expand(imag + gap * real)
    return real, imag


def normalized_gram(gaps, lengths, signs):
    direction = s.Matrix([1, 0])
    columns = []
    for gap, length, sign in zip(gaps, lengths, signs):
        columns.append(sign * length * direction)
        cosine = (1 - gap**2) / (1 + gap**2)
        sine = 2 * gap / (1 + gap**2)
        direction = s.Matrix([[cosine, -sine], [sine, cosine]]) * direction
    encoder = s.Matrix.hstack(*columns)
    return (encoder.T * encoder).applyfunc(s.cancel)


def constrained_face(cap, a, lengths, signs):
    count = len(lengths)
    fixed = (a,) * (count - 1)
    real, imag = gap_product(fixed)
    assert imag > 0
    closing = real / imag
    assert closing > a
    gaps = (*fixed, closing)
    assert a**2 == (1 - cap) / (1 + cap)
    boundary, positive_argument = gap_product(gaps)
    assert boundary == 0 and positive_argument > 0
    assert imag == positive_argument / (1 + closing**2)
    variables = s.symbols(f"t:{count}", real=True)
    p, _ = gap_product(variables)
    point = dict(zip(variables, gaps))
    for variable, gap in point.items():
        assert p.diff(variable).subs(point) == -positive_argument / (1 + gap**2)
    gram = normalized_gram(gaps, lengths, signs)
    assert gram.rank() == 2
    for i in range(count):
        for j in range(i + 1, count):
            ceiling = cap**2 * gram[i, i] * gram[j, j]
            if j == i + 1:
                assert gram[i, j] ** 2 == ceiling
            else:
                assert gram[i, j] ** 2 < ceiling
    return closing, gram


def duplicate_line_stationarity():
    q = R(1, 4)
    length_two, length_three, angle = s.symbols("d2 d3 t", positive=True)
    scale = s.Symbol("sigma", positive=True)
    beta = s.symbols("b:3", real=True)
    coordinates = (scale, length_two, length_three, angle, *beta)
    witness = (R(1, 2), s.S.One, s.sqrt(2), s.S.One, 0, 0, 0)
    point = dict(zip(coordinates, witness))
    gram = normalized_gram(
        (s.S.Zero, angle, 1 / angle), (s.S.One, length_two, length_three), (1, 1, 1)
    )
    assert gram.subs(point) == s.Matrix([[1, 1, 0], [1, 1, 0], [0, 0, 2]])
    mean = q / 2
    square_moment = 8 * q / 3 + 4 * mean**2
    cross_moment = 4 * q / 3 + 2 * mean**2
    assert cross_moment / square_moment == witness[0]
    loss = 0
    gradient = s.zeros(1, len(coordinates))
    for i in range(3):
        row_order = [i] + [j for j in range(3) if j != i]
        row = s.Matrix([scale * gram[i, j] for j in row_order] + [scale * beta[i]])
        values = tuple(row.subs(point))
        row_loss, row_gradient, variables, guards = row_chart(q, values)
        row_point = dict(zip(variables, values))
        assert all(guard.subs(row_point) >= 0 for guard in guards)
        loss += row_loss.subs(row_point)
        partials = s.Matrix([row_gradient]).subs(row_point)
        gradient += partials * row.jacobian(coordinates).subs(point)
    assert gradient.applyfunc(s.simplify) == s.zeros(1, len(coordinates))
    assert loss == q - cross_moment**2 / square_moment == R(13, 192)
    return loss


def replay():
    three_gaps, gram = constrained_face(R(4, 5), R(1, 3), (1, R(3, 2), R(2, 3)), (1, -1, 1))
    assert three_gaps == R(4, 3)
    assert tuple(gram[i, j] for i, j in [(0, 1), (0, 2), (1, 2)]) == (R(-6, 5), R(14, 75), R(-4, 5))
    five_gaps, _ = constrained_face(R(15, 17), R(1, 4), (1,) * 5, (1, -1, 1, 1, -1))
    assert five_gaps == R(161, 240)
    assert gap_product((2, 2, 2, 2, R(7, 24))) == (0, R(-625, 24))

    assert gap_product((1, 1)) == (0, 2)
    assert normalized_gram((s.S.One, s.S.One), (1, 1), (1, 1)) == s.eye(2)
    h = (1 + s.sqrt(5)) / 4
    pentagon_gap_squared = 1 - 2 / s.sqrt(5)
    assert s.simplify(pentagon_gap_squared - (1 - h) / (1 + h)) == 0
    assert 0 < pentagon_gap_squared < R(1, 8)
    a = s.sqrt(pentagon_gap_squared)
    boundary, positive_argument = gap_product((a,) * 5)
    assert s.simplify(boundary) == 0
    assert s.simplify(positive_argument / a - (5 - 10 * a**2 + a**4)) == 0
    print("Exact three- and five-line gap charts and packing endpoints: PASS")
    print(f"Duplicate-line face at c=1, q=1/4: stationary loss {duplicate_line_stationarity()}")


if __name__ == "__main__":
    replay()
