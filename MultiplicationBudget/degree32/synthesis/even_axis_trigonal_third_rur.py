"""Verify the marked nine-row intersections from their modular univariate representations."""
import gzip
import json
from pathlib import Path

from flint import nmod_poly
from even_axis_trigonal import rows

PRIME = 65521
DATA = Path(__file__).with_name("even-axis-trigonal-third-rur.json.gz")


def verify(extra_row, coefficients):
    modulus, s_value, k_value, c_value = (nmod_poly(v, PRIME) for v in coefficients)
    assert modulus.degree() == {5: 1525, 6: 1577}[extra_row]
    assert modulus.gcd(modulus.derivative()).degree() == 0
    zero = modulus*0
    one = modulus**0
    b_value = nmod_poly([0, 1], PRIME)

    def inverse(value):
        divisor, multiplier, _ = value.xgcd(modulus)
        assert divisor.degree() == 0
        return multiplier*pow(int(divisor[0]), -1, PRIME) % modulus

    values = {1: c_value, 2: b_value, 3: 2*one, 9: s_value, 10: k_value}
    _, _, source = rows()
    max_power = max(max(m) for f in source for m in f.to_dict())

    def powers():
        table = {}
        for index, value in values.items():
            table[index] = [one, value]
            for _ in range(2, max_power+1):
                table[index].append(table[index][-1]*value % modulus)
        return table

    def evaluate(poly, table=None):
        if table is None:
            table = powers()
        result = zero
        for monomial, coeff in poly.to_dict().items():
            term = one
            for index, power in enumerate(monomial):
                if power:
                    term = term*table[index][int(power)] % modulus
            scalar = int(coeff.numerator)*pow(int(coeff.denominator), -1, PRIME)
            result += term*(scalar % PRIME)
        return result % modulus

    def solve_linear(row, index):
        values[index] = zero
        slope = evaluate(source[row].derivative(index))
        values[index] = -evaluate(source[row])*inverse(slope) % modulus

    solve_linear(1, 0)

    def ninth_at(odd_slot):
        values[5] = odd_slot
        solve_linear(7, 6)
        solve_linear(8, 8)
        return evaluate(source[9])

    value_zero = ninth_at(zero)
    slope = ninth_at(one)-value_zero
    odd_slot = -value_zero*inverse(slope) % modulus
    assert not ninth_at(odd_slot)
    solve_linear(2, 4)
    table = powers()
    selected = (0, 1, 2, 3, 4, extra_row, 7, 8, 9)
    assert all(not evaluate(source[i], table) for i in selected)
    remaining = 11-extra_row
    assert evaluate(source[remaining], table).gcd(modulus).degree() == 0

    # Gaussian elimination in the complete product of finite residue fields.
    # Each pivot is verified to be a unit in every factor.
    variables = (0, 1, 2, 4, 5, 6, 8, 9, 10)
    matrix = [[evaluate(source[i].derivative(j), table) for j in variables] for i in selected]
    for i in range(9):
        pivot = next(j for j in range(i,9) if matrix[j][i].gcd(modulus).degree() == 0)
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        inverse_pivot = inverse(matrix[i][i])
        for j in range(i+1,9):
            multiplier = matrix[j][i]*inverse_pivot % modulus
            for k in range(i+1,9):
                matrix[j][k] = (matrix[j][k]-multiplier*matrix[i][k]) % modulus

    half = pow(2, -1, PRIME)
    divisor = [values[4], values[0]-3*half*c_value, c_value, b_value, 2*one, -one*half, one]
    residue = [zero]*16+[one]
    for i in range(10,-1,-1):
        for j in range(6):
            residue[i+j] -= residue[i+6]*divisor[j] % modulus
    w_value = half*s_value+2*one-3*pow(8, -1, PRIME)*one
    for value in (odd_slot, k_value, w_value, residue[5]):
        assert value.gcd(modulus).degree() == 0
    print(f"Row {extra_row}: {modulus.degree()} simple legal nine-row points.")
    return modulus, values


if __name__ == "__main__":
    with gzip.open(DATA, "rt", encoding="ascii") as stream:
        records = json.load(stream)
    assert len(records) == 2
    for row, record in zip((5,6), records):
        verify(row, record)
