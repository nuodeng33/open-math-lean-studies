"""Verify the two second-cap row bounds at either certified activation anchor."""

from fractions import Fraction as Q
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from verify_equilateral_tangent_slab import center_beta, center_models, Evaluation, row_moments
from verify_four_line_local_switch import Interval


def verify_second_cap(q):
    L = Q(7,20)**3/12-Q(7,20)**4/20
    assert Q(18,25)*(Q(7,4)-Q(7,20)-Q(1,500))>1
    assert Q(1,60)>L
    assert Q(9,25)**2*Q(18,25)**2*L > (
        2*Q(19,50)*(1+Q(1,500)/Q(7,20))/4500+Q(1,4500)**2/Q(7,20)
    )
    stationary,models = center_models(*row_moments(False,False),True)
    beta = center_beta(q,{False:stationary},(Q(0),Q(1,2)))
    evaluate = Evaluation((beta,Interval.point(q)))
    A,K = (evaluate.ratio(models[name]) for name in ("A","K"))
    # The all-cap replay covers both ratios up to at least 10.
    assert q-3*A.hi>Q(1,10)
    variance=q/3-q*q/4
    assert (1-Q(1,20))**2*variance<Q(1,10)
    assert (q/3)*((Q(9,2)-1)/(Q(9,2)+1))**2<Q(1,10)
    assert Q(5,4)**20<90 and Q(5,4)**10<10<Q(5,4)**11
    fixture = {"activation":[float(q),float(q)],
               "gain":[float(A.lo),float(A.hi)],"tangent":[float(K.lo),float(K.hi)]}
    script = Path(__file__).with_suffix(".cjs")
    with tempfile.TemporaryDirectory(prefix="mais-second-cap-") as scratch:
        path = Path(scratch)/"fixture.json"
        path.write_text(json.dumps(fixture),encoding="utf-8")
        subprocess.run(["node",str(script),str(path)],check=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--activation",type=Q,default=Q(147,200),choices=(Q(147,200),Q(37,50)))
    verify_second_cap(parser.parse_args().activation)
