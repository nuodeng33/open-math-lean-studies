"""Exact rational-parameter phase queries for the tied, freely biased O51 model."""

import argparse
from fractions import Fraction as F
import json
from math import isqrt
from time import monotonic

from verify_global_structure import moment_numerators, moments, polygon_moments


def constants(importance, q):
    variance = q / 3 - q * q / 4
    pure = min(1, importance) * variance
    gain = (1 + importance) * q / 3 - pure
    return pure, gain


def pure_bound(importance, q):
    pure, _ = constants(importance, q)
    largest = max(F(1), importance)
    mix = min(F(1), (1 - min(F(1), importance) / largest) / q)
    return max(F(0), pure - largest * mix * q * q / 32)


def profile(importance, q, point, integrate=moments):
    t, h, k = point
    second_1, first_1 = integrate(F(1), -t, h, q)
    second_2, first_2 = integrate(t, F(-1), k, q)
    return first_1 + importance * t * first_2, second_1 + importance * t * t * second_2


def trial_threshold(importance, q, point):
    _, gain = constants(importance, q)
    first, second = profile(importance, q, point)
    return (first * first / gain - second) / (2 * point[0] ** 2)


def rational_witness(importance, q, penalty, point, *, ties=False):
    pure, gain = constants(importance, q)
    first, second = profile(importance, q, point, polygon_moments)
    if (first, second) != profile(importance, q, point):
        raise ArithmeticError("corner moments and independent polygon quadrature disagree")
    denominator = second + 2 * penalty * point[0] ** 2
    gap = first * first / denominator - gain
    if (ties and gap != 0) or (not ties and gap <= 0):
        return None
    return dict(zip(("t", "h", "k"), point)) | {
        "scale": first / denominator,
        "energy": pure - gap,
        "gap_below_pure": gap,
    }


def trials(importance, q):
    tilts = {F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(3, 4), F(4, 5), F(1)}
    tilts |= {1 / tilt for tilt in tilts}
    # Round tilts suggested by the singleton quadratic. Every scored trial is exact.
    for fraction in (F(1, 4), F(1, 2), F(3, 4), F(7, 8)):
        r = fraction * min(1, importance)
        ratio = (importance - r) / (importance * (1 - r))
        tilt = isqrt((1024**2 * ratio.numerator) // ratio.denominator)
        if tilt > 0:
            tilts.add(F(tilt, 1024))
    mu = q / 2
    for t in sorted(tilts):
        for fraction in (F(0), F(1, 4), F(1, 2), F(3, 4), F(1)):
            yield t, fraction * mu * t * (1 + t), fraction * mu * (1 + t) / t


def faces(z3, importance, q, penalty):
    """Closed bias chambers cover all competitive points, including switching levels."""
    t, h, k = z3.Reals("t h k")

    def row(a, g, bias, own_dominates):
        levels = [bias, bias + a, bias + g, bias + a + g]
        order = (1, 3, 0, 2) if own_dominates else (1, 0, 3, 2)
        for split, corner in enumerate(order):
            active = order[:split + 1]

            def power(level, exponent):
                if not any(level.eq(levels[index]) for index in active):
                    return 0
                return z3.Product([level] * exponent)

            conditions = [levels[corner] >= 0]
            if split + 1 < len(order):
                conditions.append(levels[order[split + 1]] <= 0)
            yield conditions, moment_numerators(a, g, bias, q, power)

    tilt_one = z3.RealVal(1)
    _, gain = constants(importance, q)
    chambers = []
    for first_dominates in (True, False):
        tilt_side = t <= 1 if first_dominates else t >= 1
        for i, (domain_1, (tnum_1, unum_1)) in enumerate(row(tilt_one, -t, h, first_dominates)):
            for j, (domain_2, (tnum_2, unum_2)) in enumerate(row(t, -tilt_one, k, not first_dominates)):
                p = -(unum_1 + importance * unum_2)
                d = -2 * (tnum_1 + importance * t * t * tnum_2)
                d += 48 * penalty * t * t * t
                comparison = z3.simplify(p * p - 24 * gain * t * d, som=True)
                domain = [t > 0, tilt_side, h > -1, k > -t, *domain_1, *domain_2]
                # Biases near the origin usually give useful sparse witnesses first.
                order = (abs(i - 1) + abs(j - 1), i, j, not first_dominates)
                chambers.append((order, domain, comparison))
    chambers.sort(key=lambda entry: entry[0])
    return (t, h, k), [(domain, p) for _, domain, p in chambers]


def variance_relaxation(z3, importance, q, penalty):
    """Necessary conditions on capped squared weights and cross magnitude."""
    a, b, c = z3.Reals("A D c")
    pure, _ = constants(importance, q)
    variance = q / 3 - q * q / 4
    constraints = [a >= 0, a <= 1, b >= 0, b <= 1, c > 0, c * c >= a * b,
                   z3.Or(a == 1, b == 1, c * c == a * b)]

    def feasible(nuisance):
        first = variance * (1 - a) * (1 - a)
        second = variance * (1 - b) * (1 - b)
        left = (first, (1 - q) * first + q * q * nuisance)
        right = (second, (1 - q) * second + q * q * nuisance)
        return z3.And([row_1 + importance * row_2 + 2 * penalty * c * c <= pure
                       for row_1 in left for row_2 in right])

    nuisance = c * c / 12 - c * c * c / 48
    constraints.append(z3.Or(z3.And(c <= 2, feasible(nuisance)),
                             z3.And(c >= 2, feasible(F(1, 6)))))
    return constraints


def check_chambers(z3, variables, chambers, ties, deadline, per_face_ms):
    checks = {"sat": 0, "unsat": 0, "unknown": 0, "unchecked": 0}
    reasons = set()
    for index, (domain, polynomial) in enumerate(chambers):
        remaining_ms = int(1000 * (deadline - monotonic()))
        if remaining_ms <= 0:
            checks["unchecked"] = len(chambers) - index
            reasons.add("total time budget expired")
            break
        solver = z3.Tactic("qfnra-nlsat").solver()
        solver.set(timeout=min(remaining_ms, per_face_ms))
        solver.add(*domain, polynomial == 0 if ties else polynomial > 0)
        result = solver.check()
        checks[str(result)] += 1
        if result == z3.sat:
            model = solver.model()
            checks["unchecked"] = len(chambers) - index - 1
            return "sat", [model.eval(variable, model_completion=True) for variable in variables], checks
        if result == z3.unknown:
            reasons.add(solver.reason_unknown())
    if checks["unknown"] or checks["unchecked"]:
        return "unknown", None, checks | {"reasons": sorted(reasons)}
    return "unsat", None, checks


def model_witness(z3, values, importance, q, penalty, *, ties):
    if ties and any(z3.is_algebraic_value(value) for value in values):
        return {"exact_z3_values": dict(zip(("t", "h", "k"), (value.sexpr() for value in values)))}
    for precision in (8, 16, 32, 64, 128, 256, 512):
        point = tuple((value.approx(precision) if z3.is_algebraic_value(value) else value).as_fraction()
                      for value in values)
        if point[0] > 0:
            witness = rational_witness(importance, q, penalty, point, ties=ties)
            if witness is not None:
                return witness
    raise ArithmeticError("could not reproduce the SAT witness with rational polygon quadrature")


def run_query(args):
    importance, q, penalty = args.importance, 1 - args.sparsity, args.penalty
    pure, _ = constants(importance, q)
    upper = pure_bound(importance, q)
    result = {"importance": importance, "sparsity": args.sparsity, "pure_energy": pure}
    if args.mode == "bounds":
        lower, point = max((trial_threshold(importance, q, point), point)
                           for point in (*args.witness, *trials(importance, q)))
        if lower > upper:
            raise ArithmeticError("trial threshold contradicts the upper bound")
        return result | {"threshold_lower": max(F(0), lower), "threshold_upper": upper,
                         "lower_endpoint_trial": rational_witness(importance, q, lower, point, ties=True)
                         if lower > 0 else None}

    result["penalty"] = penalty
    if args.smt2 is None and not args.force_solver:
        if penalty >= upper:
            return result | {"phase": "pure-only", "method": "variance/nuisance bound", "pure_upper": upper}
        candidates = (*args.witness, *trials(importance, q))
        best = max(candidates, key=lambda point: trial_threshold(importance, q, point))
        witness = rational_witness(importance, q, penalty, best)
        if witness is not None:
            return result | {"phase": "mixed-beats-pure", "method": "rational trial", "witness": witness}

    import z3

    deadline = monotonic() + args.timeout_ms / 1000
    result.update(method="qfnra-nlsat", solver_version=z3.get_version_string())
    if args.smt2 == "variance" or (args.smt2 is None and not args.force_solver):
        if args.smt2 == "variance":
            solver = z3.SolverFor("QF_NRA")
        else:
            solver = z3.Tactic("qfnra-nlsat").solver()
            solver.set(timeout=min(args.timeout_ms, args.face_ms))
        solver.add(*variance_relaxation(z3, importance, q, penalty))
        if args.smt2 == "variance":
            return "(set-logic QF_NRA)\n" + solver.to_smt2()
        status = str(solver.check())
        result["variance_check"] = status
        if status == "unsat":
            return result | {"phase": "pure-only", "method": "qfnra-nlsat variance relaxation"}
        if status == "unknown":
            result["variance_reason"] = solver.reason_unknown()

    variables, chambers = faces(z3, importance, q, penalty)
    if args.smt2 is not None:
        solver = z3.SolverFor("QF_NRA")
        solver.add(z3.Or([z3.And(*domain, p == 0 if args.smt2 == "tie" else p > 0)
                          for domain, p in chambers]))
        return "(set-logic QF_NRA)\n" + solver.to_smt2()

    status, values, checks = check_chambers(z3, variables, chambers, False, deadline, args.face_ms)
    result.update(strict=status, strict_checks=checks)
    if status == "unknown":
        return result | {"phase": "unknown"}
    if status == "sat":
        return result | {"phase": "mixed-beats-pure",
                         "witness": model_witness(z3, values, importance, q, penalty, ties=False)}
    status, values, checks = check_chambers(z3, variables, chambers, True, deadline, args.face_ms)
    result.update(tie=status, tie_checks=checks)
    if status == "sat":
        return result | {"phase": "mixed/pure-tie",
                         "witness": model_witness(z3, values, importance, q, penalty, ties=True)}
    return result | {"phase": "pure-only" if status == "unsat" else "unknown"}


def parse_fraction(text):
    try:
        return F(text)
    except (ValueError, ZeroDivisionError) as error:
        raise argparse.ArgumentTypeError(f"invalid rational: {text}") from error


def parse_witness(text):
    point = tuple(map(parse_fraction, text.split(",")))
    if len(point) != 3 or point[0] <= 0:
        raise argparse.ArgumentTypeError("expected T,H,K with T > 0")
    return point


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("classify", "bounds"))
    parser.add_argument("importance", type=parse_fraction)
    parser.add_argument("sparsity", type=parse_fraction)
    parser.add_argument("penalty", type=parse_fraction, nargs="?")
    parser.add_argument("--witness", type=parse_witness, metavar="T,H,K", action="append", default=[])
    parser.add_argument("--timeout-ms", type=int, default=15_000)
    parser.add_argument("--face-ms", type=int, default=500)
    parser.add_argument("--force-solver", action="store_true")
    parser.add_argument("--smt2", choices=("strict", "tie", "variance"), help="emit an exact SMT-LIB query")
    args = parser.parse_args()
    if not (args.importance > 0 and 0 < args.sparsity < 1):
        parser.error("require I > 0 and 0 < S < 1")
    if args.mode == "classify" and (args.penalty is None or args.penalty <= 0):
        parser.error("classify requires lambda > 0")
    if args.mode == "bounds" and (args.penalty is not None or args.smt2 or args.force_solver):
        parser.error("bounds takes I and S without penalty or solver options")
    if min(args.timeout_ms, args.face_ms) < 1:
        parser.error("time limits must be positive")
    try:
        result = run_query(args)
    except ModuleNotFoundError as error:
        if error.name != "z3":
            raise
        parser.exit(2, "This query requires Z3. Install it with python -m pip install z3-solver==4.15.4.0.\n")
    print(result if isinstance(result, str) else json.dumps(result, default=str, indent=2))


if __name__ == "__main__":
    main()
