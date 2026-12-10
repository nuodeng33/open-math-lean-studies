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


def verify_second_cap(activation,stationary,models,pair_slack):
    L = Q(7,20)**3/12-Q(7,20)**4/20
    assert Q(18,25)*(Q(7,4)-Q(7,20)-Q(1,500))>1
    assert Q(1,60)>L
    assert Q(9,25)**2*Q(18,25)**2*L > (
        2*Q(19,50)*(1+Q(1,500)/Q(7,20))/4500+Q(1,4500)**2/Q(7,20)
    )
    _,gain,tangent,gain_derivative,tangent_derivative = moving_reference(
        activation,{False:stationary},{False:models},(Q(0),Q(1,2))
    )
    midpoint = (activation.lo+activation.hi)/2
    distance = activation-midpoint
    variance = midpoint/3-midpoint**2/4+(Q(1,3)-activation/2)*distance
    # The all-cap replay covers both ratios up to at least 10.
    trial_loss = (midpoint-3*gain+(1-3*gain_derivative)*distance).lo
    assert (1-Q(1,20))**2*variance.hi<trial_loss
    assert (activation.hi/3)*((Q(9,2)-1)/(Q(9,2)+1))**2<trial_loss
    assert Q(5,4)**20<90 and Q(5,4)**10<10<Q(5,4)**11
    constant = gain-Q(2,3)*tangent
    constant_derivative = gain_derivative-Q(2,3)*tangent_derivative
    assert (constant-midpoint**2/4+(constant_derivative-activation/2)*distance).lo>pair_slack
    assert (tangent-(midpoint/3-midpoint**2/4)
            +(tangent_derivative-Q(1,3)+activation/2)*distance).lo>0
    fixture = {
        "activation":nodeset(activation), "midpoint":nodeset(Interval.point(midpoint)),
        "tangent":nodeset(tangent+tangent_derivative*distance),
        "constant":nodeset(constant+constant_derivative*distance),
        "midpointConstant":nodeset(constant), "midpointTangent":nodeset(tangent),
        "constantDerivative":nodeset(constant_derivative), "tangentDerivative":nodeset(tangent_derivative),
        "pairSlack":nodeset(Interval.point(pair_slack)) if pair_slack else None,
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
    parser.add_argument("--pair-slack",type=Q,default=Q(0))
    args = parser.parse_args()
    lo,hi = args.interval or (args.activation,args.activation)
    if not Q(18,25)<=lo<=hi<=Q(19,25):
        parser.error("the analytic large-ratio bounds require 18/25 <= LO <= HI <= 19/25")
    if args.slabs<1 or args.jobs<1 or (lo==hi and args.slabs!=1):
        parser.error("positive slab and job counts are required, with one slab for a point")
    if args.pair_slack<0:
        parser.error("the pair slack must be nonnegative")
    width=(hi-lo)/args.slabs
    intervals=[Interval(lo+i*width,lo+(i+1)*width) for i in range(args.slabs)]
    stationary,models = center_models(*row_moments(False,False),True)
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        for _ in workers.map(lambda slab:verify_second_cap(slab,stationary,models,args.pair_slack),intervals):
            pass
    print("complete second-cap cover",lo,hi,"slabs",args.slabs,flush=True)
