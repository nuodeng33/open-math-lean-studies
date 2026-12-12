"""Replay tied three-feature global equilateral comparisons at rational anchors."""

from argparse import ArgumentParser
import json
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from sympy import Poly

from verify_equilateral_tangent_slab import B, U, V, center_models, moving_reference, q, row_moments, verify_tied_ratio_cap
from verify_four_line_local_switch import Interval, interval_evaluator


ACTIVATION = Q(49, 50)
# Each row gives efficiency endpoints in hundredths and an upper premium in millionths.
PREMIUMS = (
    (0, 15, 3), (15, 22, 3), (22, 30, 3), (30, 34, 3), (34, 36, 3), (36, 38, 3),
    (38, 40, 4), (40, 42, 5), (42, 44, 7), (44, 46, 11), (46, 48, 16), (48, 50, 22),
    (50, 52, 30), (52, 54, 39), (54, 56, 50), (56, 58, 62), (58, 60, 75), (60, 62, 89),
    (62, 64, 104), (64, 66, 119), (66, 68, 134), (68, 70, 149), (70, 72, 162), (72, 74, 175),
    (74, 76, 185), (76, 78, 193), (78, 80, 197), (80, 82, 199), (82, 84, 199), (84, 86, 197),
    (86, 88, 190), (88, 89, 179), (89, 90, 171), (90, 92, 162), (92, 94, 139), (94, 96, 111),
    (96, 98, 78), (98, 100, 40),
)
BOUNDS = {
    "maxHNorm": Q(143, 1000), "maxHTrace": Q(203, 1000), "maxHDiagonal": Q(9, 100),
    "maxOwn": Q(1011, 1000), "maxThreshold": Q(42, 100), "maxBiasRatio": Q(4, 1000),
    "maxEfficiencyDefect": Q(456, 1000000), "minEfficiency": Q(219, 1000),
    "minNullSquare": Q(79, 1000), "maxNullSquare": Q(781, 1000), "relativeOffError": Q(28, 100),
    "nearNullCeiling": Q(3335, 10000),
}
NEAR = {
    "hDiagonal": (11020, 11340, 1000000),
    "bias": (-1821, -1785, 1000000),
    "ratio": (1000000, 1000752, 1000000),
}
PREMIUMS_Q99 = tuple((lo, hi, gain) for (lo, hi, _), gain in zip(PREMIUMS, (
    5, 5, 5, 6, 6, 6, 6, 7, 9, 11, 15, 19, 26, 33, 42, 52, 63, 75, 88,
    101, 114, 127, 139, 150, 159, 166, 171, 172, 172, 170, 164, 154, 147, 139,
    119, 95, 65, 33,
), strict=True))
BOUNDS_Q99 = {
    **BOUNDS,
    "maxHNorm": Q(146, 1000), "maxHTrace": Q(207, 1000),
    "maxEfficiencyDefect": Q(612, 1000000), "minEfficiency": Q(199, 1000),
    "maxNullSquare": Q(802, 1000), "relativeOffError": Q(33, 100),
}
BOUNDS_Q99_SLAB = {
    **BOUNDS_Q99,
    "maxEfficiencyDefect": Q(625, 1000000), "relativeOffError": Q(34, 100),
}
NEAR_Q99 = {
    **NEAR,
    "hDiagonal": (9540, 9990, 1000000),
    "bias": (-1565, -1512, 1000000),
}


def trial_parameters(activation):
    sparsity = 1 - activation
    own = Q(6751247, 10000000) + sparsity * (Q(12506, 100000) + Q(555, 1000) * sparsity)
    raw_bias = Q(73867536, 100000000) - sparsity * (Q(910679, 1000000) + Q(612139, 1000000) * sparsity)
    return own, raw_bias


def trial_excess(activation, variance):
    """Gain over the rank-two affine loss for a feasible rational equilateral trial."""
    sparsity = 1 - activation
    own, raw_bias = trial_parameters(activation)
    threshold = 1 - raw_bias
    centered = own * raw_bias - activation / 2
    saving = activation**3 * own * (own + 1) * threshold**5 / 15
    saving += sparsity * activation**2 * own**2 * threshold**4 / 3
    return 3 * (saving - centered**2) - 2 * variance * (3 * own / 2 - 1)**2


def variance_at(activation):
    return activation / 3 - activation**2 / 4


def compact_rows(premiums, activation, variance, benchmark, bounds):
    """Aggregate the row envelopes and derive the individual chamber targets."""
    assert premiums[0][0] == 0 and premiums[-1][1] == 100
    assert all(lo < hi and cap > 0 for lo, hi, cap in premiums)
    assert all(left[1] == right[0] for left, right in zip(premiums, premiums[1:]))
    rows = [(Q(lo, 100), Q(hi, 100), Q(cap, 1000000)) for lo, hi, cap in premiums]
    p_min, p_max, deficit = Q(1), Q(0), Q(0)
    chamber_premiums = {}
    retained = 0
    for indices in combinations_with_replacement(range(len(rows)), 3):
        lo, hi, cap = zip(*(rows[index] for index in indices))
        budget = sum(cap) - benchmark.lo
        if budget < 0 or sum(lo) > 2:
            continue
        sum_floor = max(sum(lo), 2 - budget / variance.lo)
        if sum(hi) < sum_floor:
            continue
        p_min = min(p_min, *(max(l, sum_floor - sum(hi) + h) for l, h in zip(lo, hi)))
        p_max = max(p_max, *(min(h, 2 - sum(lo) + l) for l, h in zip(lo, hi)))
        deficit = max(deficit, 2 - sum_floor)
        retained += 1
        for index, credit in zip(indices, cap):
            premium = (credit - budget) * 1000000
            rounded = premium.numerator // premium.denominator
            chamber_premiums[index] = min(chamber_premiums.get(index, rounded), rounded)

    assert retained > 0 and deficit < bounds["maxEfficiencyDefect"] < 1
    assert p_min > bounds["minEfficiency"] and 1 - p_min < bounds["maxNullSquare"]
    assert 1 - p_max - deficit > bounds["minNullSquare"]
    assert deficit * (1 + deficit / p_min) < (bounds["relativeOffError"] * bounds["minNullSquare"])**2

    # The affine score region already satisfies the chamber in the hypothetical negative orientation.
    mean, sparsity = activation / 2, 1 - activation
    off_sum_cap = Q(29, 10) if p_min < Q(21, 100) else Q(27, 10)
    assert off_sum_cap**2 > 2 * (1 / p_min - 1)
    threshold_cap = sparsity.hi * off_sum_cap
    assert threshold_cap < bounds["maxThreshold"]
    assert mean.hi * threshold_cap**2 + sparsity.hi * threshold_cap < bounds["maxBiasRatio"]

    # Apply the stationary equation to the clipped bias bound.
    projector_row_l1 = Q(137, 100)
    assert (2 * projector_row_l1 - 1)**2 > 3
    diagonal_multiplier = (1 - mean.lo) * projector_row_l1**2 * bounds["maxBiasRatio"] / variance.lo
    assert 0 < diagonal_multiplier < 1
    assert (1 - bounds["minNullSquare"] + diagonal_multiplier) / (1 - diagonal_multiplier) < bounds["maxOwn"]
    bias_cap = bounds["maxBiasRatio"] * (bounds["maxOwn"] + 1)
    assert diagonal_multiplier * (bounds["maxOwn"] + 1) < bounds["maxHDiagonal"]
    norm_cap = 3 * (1 - mean.lo) * bias_cap / variance.lo
    sqrt_two_cap = Q(99, 70)
    assert sqrt_two_cap**2 > 2
    assert norm_cap < bounds["maxHNorm"] and norm_cap * sqrt_two_cap < bounds["maxHTrace"]
    print(f"competitive efficiency triples {retained}, deficit < {bounds['maxEfficiencyDefect']}", flush=True)

    return [(lo, hi, chamber_premiums[index]) for index, (lo, hi, _) in enumerate(premiums)
            if index in chamber_premiums]


def span(value):
    interval = value if isinstance(value, Interval) else Interval.point(value)
    return [float(interval.lo), float(interval.hi)]


def run_node(script, fixture, scratch, label):
    path = scratch / f"{label}.json"
    path.write_text(json.dumps(fixture), encoding="utf-8")
    script_path = Path(__file__).with_name(script)
    result = run(["node", str(script_path), str(path)], capture_output=True, text=True, check=False)
    if result.returncode:
        raise RuntimeError(f"{label} failed\n{result.stdout}{result.stderr}")
    return result.stdout


def verify_row_bounds(activation, variance, ratio_cap, rows, chamber, scratch):
    mean = activation / 2
    affine_gain = mean**2 + Q(2, 3) * variance
    variance_derivative = Q(1, 3) - mean
    center = (activation.lo + activation.hi) / 2
    center_variance = variance_at(center)
    center_gain = center**2 / 4 + Q(2, 3) * center_variance
    fixture = {
        "activationRange": span(activation), "activationCenterBracket": span(center),
        "target": span(affine_gain), "targetCenter": span(center_gain),
        "targetDerivative": span(mean + Q(2, 3) * variance_derivative),
        "tangent": span(variance), "tangentCenter": span(center_variance), "tangentDerivative": span(variance_derivative),
        "rowEfficiency": True, "nonnegativeOffset": True, "activationPolynomial": True,
        "ratios": [0, float(ratio_cap)], "localBoxes": [], "localModel": {},
        "localReference": [0.5, 0.5, 0.72, float(center)],
        "tiedAnchorRows": {"bins": rows, "chamber": chamber},
    }
    label = "chamber" if chamber else "premium"
    output = run_node("verify_equilateral_tangent_slab.cjs", fixture, scratch, label)
    counts = []
    for pattern in ("0,0", "0,1", "1,1"):
        prefix = f"middle first cap, partner atoms {pattern}: "
        boxes = [int(line[len(prefix):].split()[0]) for line in output.splitlines() if line.startswith(prefix)]
        assert len(boxes) == len(rows)
        counts.append(sum(boxes))
    print(f"{label} row bins {len(rows)}, boxes by partner atoms {counts}", flush=True)


def verify_equilateral_stationary_point(activation, near):
    H, C = row_moments(True, True)
    stationary, model = center_models(H, C, True)
    point = Interval.point
    bias, _, _, _, _ = moving_reference(activation, {True: stationary}, {True: model}, (Q(1, 2), Q(1)))
    evaluate = interval_evaluator({U: point(Q(1, 2)), V: point(Q(1, 2)), B: bias, q: activation})
    own = evaluate(C) / evaluate(H)
    for name, value in [("hDiagonal", own - Q(2, 3)), ("bias", own * bias - activation / 2)]:
        lo, hi, denominator = near[name]
        assert Q(lo, denominator) < value.lo <= value.hi < Q(hi, denominator)
    assert 0 < 1 - bias.hi <= 1 - bias.lo < 1
    print("equilateral stationary point inside the near-balanced rectangle", flush=True)


PREMIUMS_Q979 = (
    (0, 15, 3), (15, 22, 3), (22, 30, 3), (30, 34, 3), (34, 36, 3), (36, 38, 3),
    (38, 40, 4), (40, 42, 5), (42, 44, 8), (44, 46, 11), (46, 48, 16), (48, 50, 23),
    (50, 52, 30), (52, 54, 40), (54, 56, 51), (56, 58, 63), (58, 60, 77), (60, 62, 91),
    (62, 64, 106), (64, 66, 122), (66, 68, 137), (68, 70, 151), (70, 72, 165), (72, 74, 177),
    (74, 76, 188), (76, 78, 196), (78, 80, 201), (80, 82, 202), (82, 84, 202), (84, 86, 200),
    (86, 88, 193), (88, 89, 181), (89, 90, 174), (90, 92, 164), (92, 94, 142), (94, 96, 113),
    (96, 98, 79), (98, 100, 41),
)
BOUNDS_Q979 = {
    **BOUNDS,
    "maxHNorm": Q(146, 1000), "maxHTrace": Q(207, 1000),
    "maxEfficiencyDefect": Q(625, 1000000), "minEfficiency": Q(199, 1000),
    "maxNullSquare": Q(802, 1000), "relativeOffError": Q(34, 100),
    "nearNullCeiling": Q(35, 100),
}
PROJECTOR_Q979 = {
    "maxDeficit": Q(3, 1000), "maxOffDifference": Q(162, 1000),
    "radialSlope": Q(7, 100), "shapeSlope": Q(25, 10000), "curvature": Q(26, 100000),
}


def rational_pair(value):
    return [value.numerator, value.denominator]


def verify_projected_near(activation, bounds, projector, scratch):
    """Couple all three profiled rows to the same nearby rank-two projector."""
    ceiling = bounds["nearNullCeiling"]
    deficit = projector["maxDeficit"]
    smallest_null = 1 - 2 * ceiling
    smallest_projector_diagonal = 1 - ceiling
    smallest_efficiency = smallest_projector_diagonal - deficit
    assert Q(1, 3) < ceiling < Q(1, 2)
    assert bounds["maxEfficiencyDefect"] <= deficit and smallest_efficiency > Q(1, 2)
    factor = ceiling / (4 * smallest_null * smallest_projector_diagonal**2)
    ideal_difference_squared = factor * (ceiling - smallest_null)**2
    error_squared = 2 * deficit / (smallest_projector_diagonal * smallest_efficiency)
    remainder = projector["maxOffDifference"]**2 - ideal_difference_squared - error_squared
    assert remainder > 0 and remainder**2 > 4 * ideal_difference_squared * error_squared
    shape_slope = projector["shapeSlope"]
    row_factor = smallest_projector_diagonal * smallest_efficiency
    retained_slope = projector["radialSlope"] - shape_slope / row_factor
    assert retained_slope > 0
    young_coefficient = 6 * shape_slope**2 * factor / (4 * retained_slope * row_factor)
    assert young_coefficient < projector["curvature"]
    fixture = {
        "activationRange": span(activation), "maxNullSquare": rational_pair(ceiling),
        "minEfficiency": rational_pair(smallest_efficiency), "maxEfficiency": rational_pair(2 * ceiling),
        "maxOffDifference": rational_pair(projector["maxOffDifference"]),
        "radialSlope": rational_pair(projector["radialSlope"]), "shapeSlope": rational_pair(shape_slope),
        "curvature": rational_pair(projector["curvature"]), "shellCellBudget": 10000, "curveCellBudget": 1500000,
    }
    output = run_node("verify_tied_three_feature_projection.cjs", fixture, scratch, "projected-near")
    print(output.strip(), flush=True)


def verify_projected_equilateral_root(activation):
    H, C = row_moments(True, True)
    stationary, model = center_models(H, C, True)
    axis = [activation.lo + (activation.hi - activation.lo) * Q(i, 16) for i in range(17)]
    for lower, upper in zip(axis, axis[1:]):
        slab = Interval(lower, upper)
        bias, _, _, _, _ = moving_reference(slab, {True: stationary}, {True: model}, (Q(1, 2), Q(1)), 32)
        assert 0 < 1 - bias.hi <= 1 - bias.lo < Q(1, 2) and bias.lo > slab.hi / 2
        evaluate = interval_evaluator({U: Interval.point(Q(1, 2)), V: Interval.point(Q(1, 2)), B: bias, q: slab})
        assert evaluate(H).lo > 0 and evaluate(C).lo > 0
    print("positive equilateral amplitude and shallow clipping on sixteen root slabs", flush=True)


def main(center=ACTIVATION, premiums=PREMIUMS, bounds=BOUNDS, near=NEAR, radius=Q(0), projector=None,
         ratio_cap=Q(24)):
    activation = Interval(center-radius, center+radius)
    assert Q(2, 3) <= activation.lo <= activation.hi < 1
    variance = Interval(variance_at(activation.hi), variance_at(activation.lo))
    own, raw_bias = trial_parameters(activation)
    threshold = 1 - raw_bias
    assert own.lo > 0 and 0 < threshold.lo <= threshold.hi < Q(1, 2)
    shifted = q + center
    excess = Poly(trial_excess(shifted, variance_at(shifted)), q).as_expr()
    evaluate = interval_evaluator({q: Interval(-radius, radius)})
    benchmark = evaluate(excess)
    assert 0 < benchmark.lo <= benchmark.hi < variance.lo
    # Subtract the trial variance at the same q before bounding the quartic.
    # The remaining variance coefficient is f-1 <= 0 whenever the lower bound
    # contains the variance term v*f. The active-only exterior uses f=0.
    verify_tied_ratio_cap(activation.lo, variance.hi, variance.hi - benchmark.lo, ratio_cap)

    chamber = {"threshold": rational_pair(bounds["maxThreshold"]), "biasRatio": rational_pair(bounds["maxBiasRatio"])}
    rows = compact_rows(premiums, activation, variance, benchmark, bounds)
    with TemporaryDirectory(prefix="mais-tied-anchor-") as temporary:
        scratch = Path(temporary)
        verify_row_bounds(activation, variance, ratio_cap, premiums, None, scratch)
        verify_row_bounds(activation, variance, ratio_cap, rows, chamber, scratch)
        if projector is None:
            verify_equilateral_stationary_point(activation, near)
        else:
            verify_projected_equilateral_root(activation)
        stationary_fixture = {
            "activationRange": span(activation), "trialLossAboveVariance": span(-benchmark),
            "bounds": {name: rational_pair(value) for name, value in bounds.items()},
            "near": near, "outerCellBudget": 80000, "localCellBudget": 80000,
            "projectedNear": projector is not None,
        }
        if radius:
            stationary_fixture.update(
                activationCenter=span(center),
                benchmarkCenter=span(-Q(excess.subs(q, 0))),
                benchmarkDerivative=span(-evaluate(excess.diff(q))),
            )
        print(run_node("verify_tied_three_feature_stationary.cjs", stationary_fixture, scratch, "stationary").strip(), flush=True)
        if projector is not None:
            verify_projected_near(activation, bounds, projector, scratch)
    print(f"global tied equilateral optimum certified for q in [{activation.lo}, {activation.hi}]")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--activation", choices=("0.98", "0.99", "0.979-0.98"), default="0.98")
    parser.add_argument("--radius", type=Q, default=Q(0))
    args = parser.parse_args()
    if args.radius < 0:
        parser.error("radius must be nonnegative")
    if args.activation == "0.99":
        bounds = BOUNDS_Q99_SLAB if args.radius else BOUNDS_Q99
        main(Q(99, 100), PREMIUMS_Q99, bounds, NEAR_Q99, args.radius)
    elif args.activation == "0.979-0.98":
        if args.radius:
            parser.error("the 0.979-0.98 replay specifies its exact endpoints")
        main(Q(1959, 2000), PREMIUMS_Q979, BOUNDS_Q979, radius=Q(1, 2000), projector=PROJECTOR_Q979)
    else:
        main(radius=args.radius)
