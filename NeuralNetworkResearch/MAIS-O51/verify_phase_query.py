"""Verify the encoded face polynomials and reproduce decisive query examples."""

from fractions import Fraction as F
from itertools import product

import z3

from query_phase import (constants, faces, profile, pure_bound, rational_witness,
                         trial_threshold, variance_relaxation)
from verify_global_structure import polygon_moments


def check_faces(importance, q, penalty):
    variables, chambers = faces(z3, importance, q, penalty)
    _, gain = constants(importance, q)
    checked = 0

    def interior_and_corners(roots):
        cuts = sorted(set(map(F, roots)))
        samples = [(a + b) / 2 for a, b in zip(cuts, cuts[1:])]
        return cuts + samples + [cuts[0] - 1, cuts[-1] + 1]

    for t in [F(1, 3), F(1), F(3, 2)]:
        for h, k in product(interior_and_corners([-1, 0, t - 1, t]),
                            interior_and_corners([-t, 0, 1 - t, 1])):
            point = (t, h, k)
            subs = tuple(zip(variables, [z3.RealVal(str(value)) for value in point]))
            active = [polynomial for domain, polynomial in chambers
                      if z3.is_true(z3.simplify(z3.substitute(z3.And(domain), *subs)))]
            assert bool(active) == (h > -1 and k > -t), point
            if not active:
                continue
            m, d = profile(importance, q, point, polygon_moments)
            expected = (24 * t) ** 2 * (m * m - gain * (d + 2 * penalty * t * t))
            for polynomial in active:
                assert z3.simplify(z3.substitute(polynomial, *subs)).as_fraction() == expected, point
                checked += 1
    return checked


def verify():
    importance, q, penalty = F(2, 3), F(1, 10), F(1, 100)
    exact_checks = check_faces(importance, q, penalty)
    point = (F(1, 2), F(0), F(0))
    witness = rational_witness(importance, q, penalty, point)
    assert witness["scale"] == F(2145, 2179) and witness["energy"] == F(94871, 5020416)

    # The profiled equality gate has a known rational solution at this trial's
    # threshold. This does not assert the absence of a better mixed network.
    trial_penalty = trial_threshold(importance, q, point)
    equality = rational_witness(importance, q, trial_penalty, point, ties=True)
    assert equality["energy"] == F(37, 1800) and equality["gap_below_pure"] == 0
    variables, chambers = faces(z3, importance, q, trial_penalty)
    solver = z3.Tactic("qfnra-nlsat").solver()
    solver.set(timeout=1000)
    solver.add(*(variable == z3.RealVal(str(value)) for variable, value in zip(variables, point)))
    solver.add(z3.Or([z3.And(*domain, polynomial == 0) for domain, polynomial in chambers]))
    assert solver.check() == z3.sat

    upper = F(1011, 50000)
    assert upper < pure_bound(importance, q) == F(583, 28800)
    solver = z3.Tactic("qfnra-nlsat").solver()
    solver.set(timeout=1000)
    solver.add(*variance_relaxation(z3, importance, q, upper))
    assert solver.check() == z3.unsat
    assert pure_bound(F(1, 100), F(1, 2)) == 0
    assert pure_bound(F(1), F(1, 2)) == F(5, 48)
    assert pure_bound(1 / importance, q) * importance == pure_bound(importance, q)
    print(f"{exact_checks} exact face checks, rational strict and equality witnesses, "
          "variance UNSAT, and analytic cutoff boundaries passed.")


if __name__ == "__main__":
    verify()
