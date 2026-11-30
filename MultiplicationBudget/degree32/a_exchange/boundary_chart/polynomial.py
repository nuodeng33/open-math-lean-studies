"""Low-to-high coefficient arithmetic for the symbolically generated register equations."""


def coefficient(poly, degree):
    return poly[degree] if 0 <= degree < len(poly) else 0


def plus(left, right):
    return [coefficient(left, j) + coefficient(right, j)
            for j in range(max(len(left), len(right)))]


def minus(left, right):
    return [coefficient(left, j) - coefficient(right, j)
            for j in range(max(len(left), len(right)))]


def times(scalar, poly):
    return [scalar * entry for entry in poly]


def mul(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def div(numerator, monic):
    """Euclidean division by a monic polynomial."""
    assert monic[-1] == 1
    remainder = list(numerator)
    degree = len(monic) - 1
    quotient = [0] * max(0, len(numerator) - degree)
    for j in reversed(range(len(quotient))):
        quotient[j] = remainder[j + degree]
        for i, value in enumerate(monic):
            remainder[i + j] -= quotient[j] * value
    return quotient, remainder[:degree]


def residue(numerator, monic):
    """Coefficient of x^-1 in the Laurent expansion of numerator/monic at infinity."""
    return div(numerator, monic)[1][-1]
