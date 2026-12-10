"""Isolate the interior four-column optimum at the five-line packing cap."""

from fractions import Fraction as Q
from itertools import product

import sympy as sp

from verify_five_line_cap import profile_bounds
from verify_four_line_local_switch import check_root, energy, geometry, interval_evaluator


def check_endpoint():
    A, D, T, V, z, k = sp.symbols("A D T V z k")
    c, w, p, middle = geometry(k, z)
    norms, thresholds = (A, D, D, A), (T, V, V, T)
    objective = energy(norms, thresholds, k, z)
    variables = (A, D, T, V, z, k)
    equations = [objective.diff(x) for x in variables[:-1]] + [4*c*c-2*c-1]
    center = tuple(map(Q, (
        "1.153283788203523", "1.128731400341566",
        "0.198943655805577", "0.154481776251055",
        "0.021978664399600", "0.324919696232906",
    )))
    box = check_root(equations, variables, center, Q(1, 10**11))
    evaluate = interval_evaluator(box)

    for value, lo, hi in (
        (c, "0.808", "0.809017"),
        (A*A, "1.322", "1.340"), (D*D, "1.267", "1.285"),
        (T, "0.194", "0.204"), (V, "0.150", "0.160"),
        (w, "0.345", "0.358"),
        (objective, "0.053634199", "0.053634202"),
    ):
        bound = evaluate(value)
        assert Q(lo) < bound.lo <= bound.hi < Q(hi)

    signed = ((1, -c, p, w), (-c, 1, -middle, p),
              (p, -middle, 1, -c), (w, p, -c, 1))
    for i, (norm, threshold) in enumerate(zip(norms, thresholds)):
        for entry in signed[i]:
            coefficient = evaluate(sp.sympify(entry))
            assert coefficient.lo*coefficient.hi > 0
        for mask in product((0, 1), repeat=4):
            preactivation = -norm**2*threshold + sum(
                norm*norms[j]*signed[i][j]*mask[j] for j in range(4)
            )
            vertex = evaluate(preactivation)
            assert vertex.lo*vertex.hi > 0
    for i, j, rho in ((0, 3, w), (0, 2, p), (1, 3, p)):
        for target in (i, j):
            assert evaluate(
                rho*norms[i]*norms[j]-norms[target]**2*thresholds[target]
            ).lo > 0

    # The two-leakage pentagon gain bracket is certified by verify_five_line_cap.
    (gain_lo, gain_hi), _ = profile_bounds(
        (Q("0.30901699"), Q("0.30901700")),
        (Q("0.2060600"), Q("0.2060601")),
        2,
    )
    value = evaluate(objective)
    lower_jump = Q(1, 3)+value.lo-5*(Q(1, 3)-gain_lo)
    upper_jump = Q(1, 3)+value.hi-5*(Q(1, 3)-gain_hi)
    assert Q("0.3078393") < lower_jump <= upper_jump < Q("0.3078395")


if __name__ == "__main__":
    check_endpoint()
    print("five-line left limit: isolated four-column root, cube signs and jump bounds passed")
