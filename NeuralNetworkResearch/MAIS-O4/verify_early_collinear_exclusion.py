"""Bound one-axis loss at rational activations and interpolate by support weight."""

import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import subprocess

import sympy as sp

from exact_support_loss import conditional_output
from verify_equilateral_tangent_slab import SHAPE, row_moments
from verify_four_line_cap import bernstein_lower_bound


ANCHORS = tuple((Q(q), Q(loss)) for q, loss in (
    ('.525', '.08255'), ('.535', '.08472'), ('.555', '.08909'), ('.580', '.09405'), ('.615', '.10022'),
))
RATIO, BIAS, SCALE = sp.symbols("r t s")
MIDPOINT = {RATIO: sp.Rational(1, 2), BIAS: sp.Rational(1, 2)}


def conditional_row_moments(q, own, off, bias, positive):
    """Moments in one bias chamber, with the reflected partner atom at one if positive."""
    sparsity = 1-q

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
    return tuple(sp.cancel(sparsity*a+q*(b-c)/off) for a, b, c in zip(atom, high, low))


def row_gain(q, own, off, bias, amplitude, positive):
    h, c = conditional_row_moments(q, own, off, bias, positive)
    gain = sp.cancel(2*amplitude*c-amplitude**2*h)

    # Check the chamber formula against independent support integrals.
    for r, t in ((Q(3, 8), Q(1, 4)), (Q(2, 3), Q(3, 4))):
        point = {RATIO: r, BIAS: t, SCALE: Q(7, 8)}
        gain_at = Q(gain.subs(point))
        a, d, offset, level = map(lambda value: Q(value.subs(point)), (own, off, bias, amplitude))
        actual = 0
        sparsity = 1-q
        for i in (0, 1):
            for j in (0, 1):
                weights = ((level*a,) if i else ())+((level*d if positive else -level*d,) if j else ())
                square, cross = conditional_output(weights, level*(offset-positive*d), 0 if i else None)
                actual += q**(i+j)*sparsity**(2-i-j)*(cross-square)
        assert gain_at == actual
    return gain


def bernstein_table(gain, ratio_center=sp.Rational(1, 2)):
    numerator, denominator = sp.fraction(gain)
    (((power,), divisor),) = sp.Poly(denominator, RATIO).terms()
    assert divisor > 0
    p = sp.Poly(numerator, BIAS)
    coefficients = []
    for index in range(p.degree()+1):
        coefficient = sum(p.nth(j)*sp.Rational(comb(index, j), comb(p.degree(), j))
                          for j in range(index+1))
        shifted = coefficient.subs({RATIO: RATIO+ratio_center, SCALE: SCALE+1})
        coefficients.append([[i, j, str(c.p), str(c.q*divisor)]
                             for (i, j), c in sp.Poly(shifted, RATIO, SCALE).terms()])
    return [power, coefficients]


def tables(q):
    for positive in (False, True):
        sign = []
        for strong in (True, False):
            own, off = (sp.Integer(1), RATIO) if strong else (RATIO, sp.Integer(1))
            amplitude = SCALE if strong else SCALE*RATIO
            edges = (-own, off-own, 0, off) if strong else (-own, 0, off-own, off)
            sign.append([bernstein_table(row_gain(q, own, off, l+(u-l)*BIAS, amplitude, positive))
                         for l, u in zip(edges, edges[1:])])
        yield sign


def trial_profile():
    u, v, beta, activation = SHAPE
    shape = {u: Q(1, 2), v: Q(1, 2), beta: 5*activation/4-Q(11, 24)}
    h, c = (sp.cancel(moment.subs(shape)) for moment in row_moments(False, False))
    return activation, sp.cancel(activation-3*c*c/h)


def verify_outer_bounds(q, pair_floor, ratio_floor):
    variance = q/3-q*q/4
    assert q/3*Q(5, 7)**2 > pair_floor
    assert 2*variance*Q(3, 4)**2 > pair_floor
    assert variance*(1-6*ratio_floor**2)**2 > pair_floor


def verify_interpolation():
    activation, trial = trial_profile()
    q, pair_floor = ANCHORS[0]
    triangle_loss = Q(trial.subs(activation, q))
    # Support weights at nearby activations change by at most these factors.
    radius = Q(1, 20000)
    ratio_error = radius/min(q, 1-q)
    gap = (1-ratio_error)**2*pair_floor-(1+ratio_error)**3*triangle_loss
    new_lower = q-radius
    assert new_lower/3*Q(5, 7)**2 > (1+ratio_error)**3*triangle_loss

    numerator, denominator = sp.fraction(sp.cancel(trial.diff(activation, 2)))
    slope_numerator, slope_denominator = sp.fraction(sp.cancel(activation/3*Q(5, 7)**2-trial))
    derivative_sign = sp.sign(denominator.subs(activation, q))
    slope_sign = sp.sign(slope_denominator.subs(activation, q))
    for (left, floor_left), (right, floor_right) in zip(ANCHORS, ANCHORS[1:]):
        span = ((left, right), (Q(0), Q(1)))
        bounds = (derivative_sign*(denominator-numerator), derivative_sign*(denominator+numerator),
                  slope_sign*slope_numerator, slope_sign*slope_denominator)
        for expression in bounds:
            assert bernstein_lower_bound(expression, (activation, BIAS), span) > 0
        width = right-left
        component = min(left, 1-right)
        ratio_loss = (width/(2*component))**2
        assert max(floor_left, floor_right) <= Q(1, 8)
        endpoint_margin = min(floor_left-Q(trial.subs(activation, left)),
                              floor_right-Q(trial.subs(activation, right)))
        gap = min(gap, endpoint_margin-width**2/8-ratio_loss/8)

    coherence_gap = Q(1, 100000)
    assert 2*6**2 < 9**2 and 6*coherence_gap+81*coherence_gap**2 < gap
    assert gap > Q(8, 100000)
    print(f"Exact interpolated loss gap > {float(gap):.9g}", flush=True)


def verify_competitive_efficiency_guard():
    """Exclude near-perfect projected rows in the three-feature transition range."""
    activation, trial = trial_profile()
    left, right = Q('.595'), Q('.605')
    q0, lower0 = ANCHORS[-2]
    q1, lower1 = ANCHORS[-1]
    chord = lower0+(lower1-lower0)*(activation-q0)/(q1-q0)
    weight_error = ((q1-q0)/(2*min(q0, 1-q1)))**2
    loss_margin = Q('.00312')
    variance = activation/3-activation**2/4
    for comparison in ((1-weight_error)*chord-trial-loss_margin,
                       variance-trial, left*Q(5, 7)**2/3-trial):
        numerator, denominator = sp.fraction(sp.cancel(comparison))
        sign = sp.sign(denominator.subs(activation, left))
        span = ((left, right), (Q(0), Q(1)))
        assert bernstein_lower_bound(sign*numerator, (activation, BIAS), span) > 0
        assert bernstein_lower_bound(sign*denominator, (activation, BIAS), span) > 0

    ceiling = Q('.987')
    deficit_ratio = (1-ceiling)/ceiling
    assert Q(2, 9)*deficit_ratio+deficit_ratio**2/9 < loss_margin
    a = SCALE
    bound = (loss_margin-Q(2, 9)*a*deficit_ratio-(a*deficit_ratio)**2/9)*(a+1)**2
    bound += left*(a-1)**2/3
    pending = [(Q(1), Q(6))]
    accepted = 0
    while pending:
        lo, hi = pending.pop()
        if bernstein_lower_bound(bound, (a, BIAS), ((lo, hi), (Q(0), Q(1)))) > 0:
            accepted += 1
            continue
        assert hi-lo > Q(1, 100000)
        mid = (lo+hi)/2
        pending.extend(((lo, mid), (mid, hi)))
    print(f"Competitive Gram efficiency below {ceiling} on [.595,.605]; {accepted} slope slabs", flush=True)


def run_cover(q, pair_floor, ratio_floor, source):
    script = Path(__file__).with_suffix(".cjs")

    def pair(value):
        return [value.numerator, value.denominator]

    verify_outer_bounds(q, pair_floor, ratio_floor)
    data = {**source, "activation": pair(q), "ratioFloor": pair(ratio_floor),
            "threshold": pair(2*q/3-pair_floor)}
    subprocess.run(["node", str(script)], input=json.dumps(data), text=True, check=True)


def verify_anchor(q, pair_floor, ratio_floor):
    run_cover(q, pair_floor, ratio_floor, {"rows": list(tables(q))})


if __name__ == "__main__":
    verify_interpolation()
    verify_competitive_efficiency_guard()
    for q, pair_floor in ANCHORS:
        ratio_floor = Q(1, 10) if q == ANCHORS[0][0] else Q(1, 20)
        verify_anchor(q, pair_floor, ratio_floor)
