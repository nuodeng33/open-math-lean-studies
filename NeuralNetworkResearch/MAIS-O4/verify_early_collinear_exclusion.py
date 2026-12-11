"""Generate exact tied row gain polynomials at q=21/40 and check their cover."""

import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import subprocess

import sympy as sp

from exact_support_loss import conditional_output
from verify_equilateral_tangent_slab import SHAPE, row_moments


ACTIVATION = Q(21, 40)
GAIN_CEILING = Q(5349, 20000)
RATIO, BIAS, SCALE = sp.symbols("r t s")
MIDPOINT = {RATIO: sp.Rational(1, 2), BIAS: sp.Rational(1, 2)}


def row_gain(own, off, bias, amplitude, positive):
    """Gain in one bias chamber, with the reflected partner atom at one if positive."""
    q, sparsity = ACTIVATION, 1-ACTIVATION

    def pp(value, degree):
        return value**degree if value.subs(MIDPOINT) > 0 else 0

    def own_moments(offset):
        return (
            sparsity*pp(offset, 2)+q*(pp(own+offset, 3)-pp(offset, 3))/(3*own),
            q*(pp(own+offset, 2)/(2*own)+(pp(offset, 3)-pp(own+offset, 3))/(6*own**2)),
        )

    def primitive(offset):
        return (
            sparsity*pp(offset, 3)/3+q*(pp(own+offset, 4)-pp(offset, 4))/(12*own),
            q*(pp(own+offset, 3)/(6*own)+(pp(offset, 4)-pp(own+offset, 4))/(24*own**2)),
        )

    atom = own_moments(bias-off if positive else bias)
    high, low = primitive(bias), primitive(bias-off)
    h, c = (sp.cancel(sparsity*a+q*(b-c)/off) for a, b, c in zip(atom, high, low))
    gain = sp.cancel(2*amplitude*c-amplitude**2*h)

    # Check the chamber formula against independent support integrals.
    for r, t in ((Q(3, 8), Q(1, 4)), (Q(2, 3), Q(3, 4))):
        point = {RATIO: r, BIAS: t, SCALE: Q(7, 8)}
        gain_at = Q(gain.subs(point))
        a, d, offset, level = map(lambda value: Q(value.subs(point)), (own, off, bias, amplitude))
        actual = 0
        for i in (0, 1):
            for j in (0, 1):
                weights = ((level*a,) if i else ())+((level*d if positive else -level*d,) if j else ())
                square, cross = conditional_output(weights, level*(offset-positive*d), 0 if i else None)
                actual += q**(i+j)*sparsity**(2-i-j)*(cross-square)
        assert gain_at == actual
    return gain


def bernstein_table(gain):
    numerator, denominator = sp.fraction(gain)
    (((power,), divisor),) = sp.Poly(denominator, RATIO).terms()
    assert divisor > 0
    p = sp.Poly(numerator, BIAS)
    coefficients = []
    for index in range(p.degree()+1):
        coefficient = sum(p.nth(j)*sp.Rational(comb(index, j), comb(p.degree(), j))
                          for j in range(index+1))
        shifted = coefficient.subs({RATIO: RATIO+sp.Rational(1, 2), SCALE: SCALE+1})
        coefficients.append([[i, j, int(c.p), int(c.q*divisor)]
                             for (i, j), c in sp.Poly(shifted, RATIO, SCALE).terms()])
    return [power, coefficients]


def tables():
    for positive in (False, True):
        sign = []
        for strong in (True, False):
            own, off = (sp.Integer(1), RATIO) if strong else (RATIO, sp.Integer(1))
            amplitude = SCALE if strong else SCALE*RATIO
            edges = (-own, off-own, 0, off) if strong else (-own, 0, off-own, off)
            sign.append([bernstein_table(row_gain(own, off, l+(u-l)*BIAS, amplitude, positive))
                         for l, u in zip(edges, edges[1:])])
        yield sign


def verify_constants():
    q = ACTIVATION
    u, v, beta, activation = SHAPE
    shape = {u: Q(1, 2), v: Q(1, 2), beta: 5*q/4-Q(11, 24), activation: q}
    h, c = (Q(moment.subs(shape)) for moment in row_moments(False, False))
    triangle_loss = q-3*c*c/h
    pair_floor = 2*q/3-GAIN_CEILING
    variance = q/3-q*q/4
    assert q/3*Q(5, 7)**2 > pair_floor
    assert 2*variance*Q(3, 4)**2 > pair_floor
    assert variance*Q(47, 50)**2 > pair_floor

    # Support weights at nearby activations change by at most these factors.
    radius = Q(1, 20000)
    ratio_error = radius/min(q, 1-q)
    gap = (1-ratio_error)**2*pair_floor-(1+ratio_error)**3*triangle_loss
    new_lower = q-radius
    assert new_lower/3*Q(5, 7)**2 > (1+ratio_error)**3*triangle_loss
    coherence_gap = Q(1, 100000)
    assert 2*6**2 < 9**2 and 6*coherence_gap+81*coherence_gap**2 < gap
    print(f"Exact loss gap on the activation interval > {float(gap):.9g}", flush=True)


if __name__ == "__main__":
    verify_constants()
    data = {"rows": list(tables()), "threshold": [GAIN_CEILING.numerator, GAIN_CEILING.denominator]}
    script = Path(__file__).with_suffix(".cjs")
    subprocess.run(["node", str(script)], input=json.dumps(data), text=True, check=True)
