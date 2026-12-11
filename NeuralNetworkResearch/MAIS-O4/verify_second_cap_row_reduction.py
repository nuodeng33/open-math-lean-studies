"""Verify the two second-cap row bounds on a certified activation slab."""

from fractions import Fraction as Q
from concurrent.futures import ThreadPoolExecutor
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from verify_equilateral_tangent_slab import center_models, moving_reference, nodeset, row_moments
from verify_four_line_local_switch import Interval


def verify_second_cap(activation,stationary,models,pair_slack,opposite_slack,balance_slack,covered_ratio):
    L = Q(7,20)**3/12-Q(7,20)**4/20
    assert Q(18,25)*(Q(7,4)-Q(7,20)-Q(1,500))>1
    assert Q(1,60)>L
    # Divide the clipping comparison by q times the offset before bounding q.
    assert Q(18,25)**3*L/4 > (
        (1+Q(1,500)/Q(7,20))/4500+Q(1,4500)**2/(Q(18,25)*Q(7,20))
    )
    _,gain,tangent,gain_derivative,tangent_derivative = moving_reference(
        activation,stationary,models,(Q(0),Q(1) if True in models else Q(1,2))
    )
    midpoint = (activation.lo+activation.hi)/2
    distance = activation-midpoint
    variance = midpoint/3-midpoint**2/4+(Q(1,3)-activation/2)*distance
    # The all-cap replay covers both ratios up to at least 10.
    trial_loss = (midpoint-3*gain+(1-3*gain_derivative)*distance).lo
    if covered_ratio==10:
        assert (1-Q(1,20))**2*variance.hi<trial_loss
        assert (activation.hi/3)*((Q(9,2)-1)/(Q(9,2)+1))**2<trial_loss
        assert Q(5,4)**20<90 and Q(5,4)**10<10<Q(5,4)**11
    constant = gain-Q(2,3)*tangent
    constant_derivative = gain_derivative-Q(2,3)*tangent_derivative
    assert (constant-midpoint**2/4+(constant_derivative-activation/2)*distance).lo>pair_slack-balance_slack
    tangent_floor = (tangent+tangent_derivative*distance).lo
    assert (tangent-(midpoint/3-midpoint**2/4)
            +(tangent_derivative-Q(1,3)+activation/2)*distance).lo>0
    if opposite_slack:
        # Both off ratios at most 1/3 imply kappa <= 2/9 and minRatioSqTwice <= kappa.
        small_ratio_deficit = (1-Q(2,9))**2/(2*(1+Q(2,9))*(1+Q(2,3)))
        assert tangent_floor*small_ratio_deficit>pair_slack
    fixture = {
        "activation":nodeset(activation), "midpoint":nodeset(Interval.point(midpoint)),
        "tangent":nodeset(tangent+tangent_derivative*distance),
        "constant":nodeset(constant+constant_derivative*distance),
        "midpointConstant":nodeset(constant), "midpointTangent":nodeset(tangent),
        "constantDerivative":nodeset(constant_derivative), "tangentDerivative":nodeset(tangent_derivative),
        "pairSlack":nodeset(Interval.point(pair_slack)) if pair_slack else None,
        "oppositeSlack":opposite_slack,
        "balanceSlack":nodeset(Interval.point(balance_slack)),
        "largeRatioMaxOwn":nodeset(Interval.point(1/covered_ratio)),
    }
    script = Path(__file__).with_suffix(".cjs")
    with tempfile.TemporaryDirectory(prefix="mais-second-cap-") as scratch:
        path = Path(scratch)/"fixture.json"
        path.write_text(json.dumps(fixture),encoding="utf-8")
        subprocess.run(["node",str(script),str(path)],check=True)
    print("certified second-cap slab",activation.lo,activation.hi,flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    domain = parser.add_mutually_exclusive_group()
    domain.add_argument("--activation",type=Q,default=Q(147,200))
    domain.add_argument("--interval",nargs=2,type=Q,metavar=("LO","HI"))
    parser.add_argument("--slabs",type=int,default=1)
    parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--covered-ratio",type=Q,default=Q(10),
                       help="ratio limit already checked by the tied row comparison")
    slack=parser.add_mutually_exclusive_group()
    slack.add_argument("--pair-slack",type=Q,default=Q(0))
    slack.add_argument("--balance-slack",type=Q,default=Q(0),
                       help="allow slack on large ratios, repaid by smaller rows' partners")
    parser.add_argument("--opposite-slack",action="store_true",
                        help="use the opposite row or the four-line efficiency deficit")
    args = parser.parse_args()
    lo,hi = args.interval or (args.activation,args.activation)
    if not Q(18,25)<=lo<=hi<=1:
        parser.error("the analytic large-ratio bounds require 18/25 <= LO <= HI <= 1")
    if not 1<args.covered_ratio<500:
        parser.error("--covered-ratio must lie between 1 and 500")
    if args.slabs<1 or args.jobs<1 or (lo==hi and args.slabs!=1):
        parser.error("positive slab and job counts are required, with one slab for a point")
    if args.pair_slack<0 or args.balance_slack<0:
        parser.error("the slack must be nonnegative")
    if args.opposite_slack and not args.pair_slack:
        parser.error("--opposite-slack requires a positive --pair-slack")
    width=(hi-lo)/args.slabs
    intervals=[Interval(lo+i*width,lo+(i+1)*width) for i in range(args.slabs)]
    chambers = (False,True) if hi>Q(77,100) else (False,)
    profiles = {upper:center_models(*row_moments(upper,upper),True) for upper in chambers}
    stationary = {upper:profile[0] for upper,profile in profiles.items()}
    models = {upper:profile[1] for upper,profile in profiles.items()}
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        for _ in workers.map(lambda slab:verify_second_cap(
                slab,stationary,models,args.pair_slack,args.opposite_slack,args.balance_slack,
                args.covered_ratio),intervals):
            pass
    print("complete second-cap cover",lo,hi,"slabs",args.slabs,flush=True)
