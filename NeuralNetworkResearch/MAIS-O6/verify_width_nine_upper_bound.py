"""Replay the exact point checks for WIDTH-NINE-UPPER-BOUND.md.

Pass certificates/p05_H08_qsqrt5_best.json from the archived O62 follow-up v2.
No floating-point computation is used.
"""
import argparse
import json
import re
from pathlib import Path

from sympy import CRootOf, QQ, sqrt, sympify, symbols
from sympy.polys.matrices import DomainMatrix


def load_certificate(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    assert (data["p"], data["H"]) == (5, 8)
    field = QQ.algebraic_field(sqrt(5))

    def convert(value):
        assert re.fullmatch(r"[0-9r+*/() \-]+", value)
        return field.from_sympy(sympify(value, locals={"r": sqrt(5)}))

    x, y, v = ([[convert(value) for value in row] for row in data[key]]
               for key in ("x", "y", "V"))
    assert len(x) == len(y) == 8 and len(v) == 5
    assert all(len(row) == 5 for row in x + y)
    assert all(len(row) == 8 for row in v)
    return x, y, v, tuple(convert(t) for t in data["t"]), field


def verify_fit_and_rank(x, y, v, field):
    zero = field.zero
    rows = []
    for c in range(5):
        for a in range(5):
            for b in range(5):
                scores = [x[j][a] + y[j][b] for j in range(8)]
                value = sum((v[c][j] * score**2 for j, score in enumerate(scores)), zero)
                assert value == field.convert(int((a + b) % 5 == c))
                row = []
                for j, score in enumerate(scores):
                    derivative = 2 * v[c][j] * score
                    row.extend(derivative if k == a else zero for k in range(5))
                    row.extend(derivative if k == b else zero for k in range(5))
                    row.extend(score**2 if k == c else zero for k in range(5))
                rows.append(row)

    rank = DomainMatrix(rows, (125, 120), field).rank()
    assert rank == 98
    print("Exact target equations: 125. Jacobian rank: 98.")


def verify_norm(x, y, v, field):
    scales = tuple(field.convert(a) / b for a, b in
                   ((1, 2), (3, 2), (3, 2), (1, 1), (1, 1), (5, 4), (5, 4), (1, 4)))
    zero = field.zero
    square_norm = zero
    for j, scaling in enumerate(scales):
        shift = (sum(y[j], zero) - sum(x[j], zero)) / 10
        input_norm = sum(((value + shift)**2 for value in x[j]), zero)
        input_norm += sum(((value - shift)**2 for value in y[j]), zero)
        output_norm = sum((row[j]**2 for row in v), zero)
        square_norm += scaling**2 * input_norm + output_norm / scaling**4

    rational_part = QQ(352857419, 202500)
    radical_coefficient = QQ(-122866489, 162000)
    root = field.from_sympy(sqrt(5))
    assert square_norm == rational_part + radical_coefficient * root
    assert QQ(559, 250)**2 < 5
    assert radical_coefficient < 0
    assert rational_part + radical_coefficient * QQ(559, 250) < 47
    print("Squared norm after the displayed gauge adjustment: < 47.")


def verify_family_incidence(x, y, v, t, field):
    """Check the hypotheses for the mixed triple and the two pure pairs."""
    z = symbols("z")
    cyclotomic = QQ.algebraic_field(CRootOf(z**4 + z**3 + z**2 + z + 1, 0))
    root = cyclotomic.unit
    one, zero = cyclotomic.one, cyclotomic.zero
    sqrt_five = 1 + 2 * (root + root**4)
    assert sqrt_five**2 == cyclotomic.convert(5)

    # Interpret this exact field map at the primitive root exp(2*pi*i/5).
    def in_cyclotomic(value):
        coefficients = value.to_list()
        total = zero
        for coefficient in coefficients:
            total = total * sqrt_five + coefficient
        return total

    def conjugate(value):
        return sum((coefficient * root**((-degree) % 5)
                    for (degree,), coefficient in value.to_dict().items()), zero)

    def fourier(table):
        return [sum((in_cyclotomic(value) * root**((-k * a) % 5)
                     for a, value in enumerate(table)), zero) / 5 for k in range(3)]

    xh = [fourier(row) for row in x]
    yh = [fourier(row) for row in y]
    vh = [list(map(in_cyclotomic, row)) for row in v]
    t = tuple(map(in_cyclotomic, t))
    assert len(set(t)) == 3 and all(value != zero for value in t)
    e1 = sum(t, zero)
    e3 = t[0] * t[1] * t[2]

    mixed = (2, 3, 7)
    alpha = [xh[2][1], xh[2][2] / t[0]]
    beta = [yh[2][1], yh[2][2] / t[0]]
    assert all(value != zero for value in alpha + beta)
    d0 = xh[2][0] + yh[2][0]
    m2 = d0 / (t[0]**2 - e1 * t[0])
    m1 = m2 * e3
    assert m2 != zero and conjugate(m2) == m2
    for j, tj in zip(mixed, t):
        scale = xh[j][1] / alpha[0]
        assert scale != zero and conjugate(scale) == scale
        assert xh[j][2] == scale * tj * alpha[1]
        assert yh[j][1] == scale * beta[0]
        assert yh[j][2] == scale * tj * beta[1]
        assert xh[j][0] + yh[j][0] == scale * m2 * (tj**2 - e1 * tj)
        assert any(row[j] != zero for row in vh)

    twice_alpha = [alpha[1], conjugate(alpha[0])]
    twice_beta = [beta[1], conjugate(beta[0])]
    for k, pair, m in zip(range(2), ((4, 6), (0, 1)), (m1, m2)):
        ak = alpha[k]**2 / twice_alpha[k]
        pk = beta[k]**2 / twice_beta[k]
        assert pk + conjugate(ak) == -2 * m
        directions = []
        for j, sign in zip(pair, (1, -1)):
            assert xh[j][2-k] == yh[j][2-k] == zero
            assert xh[j][0] + yh[j][0] == zero
            phase = xh[j][k+1] / alpha[k]
            assert phase != zero and yh[j][k+1] / beta[k] == sign * phase
            direction = phase / conjugate(phase)
            assert direction / sign == one + 2 * m / ak
            directions.append(direction - one)
        cross = directions[0] * conjugate(directions[1])
        assert cross != conjugate(cross)

    for xa in x[5]:
        for yb in y[5]:
            assert (xa + yb)**2 == field.one
    print("Verified exact mixed triple, pure pairs, and the constant-square unit.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    x, y, v, t, field = load_certificate(args.certificate)
    verify_fit_and_rank(x, y, v, field)
    verify_norm(x, y, v, field)
    verify_family_incidence(x, y, v, t, field)


if __name__ == "__main__":
    main()
