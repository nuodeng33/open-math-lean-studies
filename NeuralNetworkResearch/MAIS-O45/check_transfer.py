"""Exact arithmetic for O45 transfer and O4's finite planar jump certificates."""

from fractions import Fraction as F


def main():
    q = F(99, 100)
    variance = q / 3 - (q / 2) ** 2
    c = F(9, 10)
    boundary = c / 2
    partial_integral = boundary**3 / 3 - boundary**4 / (3 * c)
    full_integral = (1 - boundary) * c**2 / 12
    integrated_risk = partial_integral + full_integral
    assert integrated_risk == c**2 / 12 - c**3 / 48
    assert 2 * q**2 * integrated_risk == F(8203437, 80000000)
    assert 2 * q**2 * integrated_risk > variance == F(3399, 40000)
    assert c < F(19, 20) ** 2 < 1
    assert 1 - F(16, 25) - F(12, 25) == -F(3, 25)
    print("O45 overcomplete transfer: exact nuisance risk and penalty margins passed")

    assert 199 < 15**2 and 2 < F(10, 7) ** 2
    assert F(99 + 15, 100) + F(10, 7) < F(13, 5)
    assert F(13, 10) ** 2 < 2
    print("O45 antipodal failure: active-code margin passed")

    four = (2 * F(1, 3) ** 2 + 2 * F(2, 3) ** 2 / 2) / 3
    five_upper = 5 * (F(1, 5) ** 2 + 2 * F(4, 5) ** 2 / 9) / 3
    assert four == F(2, 9) < five_upper == F(41, 135)
    assert 5 < F(7, 3) ** 2  # cos(72 degrees) < 1/3
    assert five_upper + F(200, 10000) < F(1, 3) - F(1, 40000)
    print("O4 planar thresholds: both new jump margins passed")


if __name__ == "__main__":
    main()
