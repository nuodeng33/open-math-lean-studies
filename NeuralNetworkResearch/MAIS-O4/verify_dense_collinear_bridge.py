"""Bridge the intermediate and dense one-excess collinearity exclusions."""

from fractions import Fraction as Q

import sympy as sp

from verify_early_collinear_exclusion import (
    BIAS, RATIO, SCALE, bernstein_table, conditional_row_moments, run_cover,
)
from verify_equilateral_tangent_slab import SHAPE, row_moments
from verify_four_line_cap import bernstein_lower_bound


ANCHORS = tuple((Q(q), Q(bias), Q(floor)) for q, bias, floor in (
    ('.6999', '.41654', '.1042'),
    ('.740',  '.465',   '.1053'),
    ('.770',  '.500',   '.1046'),
    ('.800',  '.532',   '.1042'),
    ('.840',  '.577',   '.1024'),
    ('.870',  '.609',   '.09995'),
    ('.900',  '.641',   '.09703'),
    ('.925',  '.667',   '.09407'),
    ('.945',  '.687',   '.09149'),
    ('.961',  '.703',   '.08925'),
    ('.976',  '.717',   '.08702'),
    ('.990',  '.729',   '.084865'),
    ('1',     '.7387',  '2497/30000'),
))


def verify_bridge():
    u, v, b, q = SHAPE
    shape = {u: Q(1, 2), v: Q(1, 2)}
    q_min = ANCHORS[0][0]
    assert q_min*Q(5, 7)**2/3 > Q(1, 9)
    assert Q(29, 16)+1/(9*q_min**2) < Q(41, 20)
    assert ANCHORS[-1][2] == Q(1, 12)-Q(1, 10000)
    lower_gap = Q(1)
    for (left, bl, fl), (right, br, fr) in zip(ANCHORS, ANCHORS[1:]):
        assert 0 < bl <= br < 1
        assert br <= Q(1, 2) or bl >= Q(1, 2)
        upper = bl >= Q(1, 2)
        bias = bl+(br-bl)*(q-left)/(right-left)
        h, c = (sp.cancel(moment.subs(shape).subs(b, bias)) for moment in row_moments(upper, upper))
        trial = sp.cancel(q-3*c*c/h)
        numerator, denominator = sp.fraction(sp.cancel(trial.diff(q, 2)))
        sign = sp.sign(denominator.subs(q, left))
        curvature = Q(3, 2)
        for expression in (sign*(curvature*denominator-numerator), sign*(curvature*denominator+numerator)):
            assert bernstein_lower_bound(expression, (q, b), ((left, right), (Q(0), Q(1)))) > 0
        endpoint_gap = min(fl-Q(trial.subs(q, left)), fr-Q(trial.subs(q, right)))
        lower_gap = min(lower_gap, endpoint_gap-(Q(41, 20)+curvature/2)*(right-left)**2/4)
    coherence_gap = Q(1, 125000)
    assert lower_gap > 6*coherence_gap+81*coherence_gap**2
    print(f"Exact lower loss margin above the triangle trial > {float(lower_gap):.9g}", flush=True)


def relaxed_tables(q):
    for positive in (False, True):
        sign = []
        for strong in (True, False):
            own, off = (sp.Integer(1), RATIO) if strong else (RATIO, sp.Integer(1))
            edges = (0, off) if strong else (0, off-own, off)
            row = []
            for left, right in zip(edges, edges[1:]):
                h, c = conditional_row_moments(q, own, off, left+(right-left)*BIAS, positive)
                row.append(tuple(bernstein_table(expr, 0) for expr in (h, c, sp.cancel(c*c-SCALE*h))))
            sign.append(row)
        yield sign


if __name__ == "__main__":
    verify_bridge()
    # The final anchor uses the dense two-row envelope checked separately.
    for q, _, floor in ANCHORS[:-1]:
        variance = q/3-q*q/4
        assert floor < variance
        ratio_floor = Q(1, 20)
        while variance*(1-6*ratio_floor**2)**2 <= floor:
            ratio_floor /= 2
        run_cover(q, floor, ratio_floor, {"relaxedRows": list(relaxed_tables(q))})
