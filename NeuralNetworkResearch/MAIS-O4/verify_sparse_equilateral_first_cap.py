"""Check the explicit sparse reciprocal comparison, with optional larger q."""

import argparse
from fractions import Fraction as Q

import sympy as sp

from verify_equilateral_tangent_slab import Evaluation, rational, recenter_ratio, row_moments
from verify_four_line_local_switch import Interval
from verify_scaled_equilateral_hessian import B, U, V, Z, q, check_hessian, potential, scaled_row_moments


W = sp.Symbol("w")
REFERENCE = Interval(Q(1, 8), Q(1, 5))
SLOPE = Interval(Q(-1, 8), Q(-1, 12))


def check_compactness(H,C,activation,ratio,offset,active_bounds,free_amplitude_lo,row_loss):
    qmax = activation.hi
    trial = Q(19, 50)
    var_per_q = Q(1, 3)-qmax/4
    active_lo,active_hi = active_bounds
    singleton_weight_per_q = (1-qmax)**2
    trial_per_q2 = sp.cancel((q-6*C+3*H).subs({U:Q(1, 2),V:Q(1, 2),B:0})/q**2)
    assert centered_bounds(trial_per_q2,(q,),(activation,)).hi < trial
    assert (1-active_lo)**2*var_per_q > trial*qmax
    assert ((active_hi-1)/(active_hi+1))**2/3 > trial*qmax
    assert 0 < ratio.lo < ratio.hi < 1
    assert 4*ratio.lo**2 < active_lo/active_hi
    assert active_hi/active_lo < 4*ratio.hi**2

    # Sum the two singleton losses in one row, separating -b/(a*u) at 1/3 and 1/2.
    singleton_loss = ratio.lo**2*min(
        8*active_lo**2/81, Q(1, 36)+active_lo**2/24, Q(1, 16)
    )
    assert singleton_weight_per_q*singleton_loss > trial*qmax

    # Bound the loss and empty-input prediction of a row reaching the tangent.
    max_potential = max(abs(potential(ratio.lo)),abs(potential(ratio.hi)))
    assert trial/3+max_potential/4 < row_loss
    assert Q(1, 3)-qmax*row_loss > 0
    assert (1-free_amplitude_lo)**2*var_per_q > qmax*row_loss
    assert (1-qmax)**3*free_amplitude_lo**2*offset.hi**2 > row_loss
    assert qmax*offset.hi < ratio.lo
    assert qmax**2*REFERENCE.hi < Q(1, 2)
    assert qmax*REFERENCE.hi < offset.hi
    print(f"Exact symmetric trial divided by q^2: {trial_per_q2}.")


def centered_bounds(expr, variables, boxes):
    center = tuple((box.lo+box.hi)/2 for box in boxes)
    evaluate = Evaluation(tuple(box-x for box,x in zip(boxes,center,strict=True)))
    return evaluate.ratio(recenter_ratio(rational(expr,variables),center))


def check_reference(H,C,h,c,h1,c1,activation):
    midpoint = {U:sp.Rational(1, 2), V:sp.Rational(1, 2)}
    stationary = (2*C.diff(B)*H-C*H.diff(B)).subs(midpoint).subs(B,q*q*W)
    normalized = sp.cancel(stationary/q**3)
    for edge,sign in ((REFERENCE.lo,1),(REFERENCE.hi,-1)):
        polynomial = normalized.subs(W,edge)
        assert centered_bounds(sign*polynomial,(q,),(activation,)).lo > 0

    # K/q² = (∂_u(C²/H)/2)/q² after factoring H=q h, C=q c.
    scaled_slope = (2*c*c1.diff(U)*h-c*c*h1.diff(U))/(2*h*h)
    scaled_slope = scaled_slope.subs(midpoint).subs(Z,q*W)
    actual = centered_bounds(scaled_slope,(q,W),(activation,REFERENCE))
    assert SLOPE.lo <= actual.lo <= actual.hi <= SLOPE.hi
    deficit = ((h1-2*c1)/3-q*c1*c1)/h
    deficit = centered_bounds(deficit.subs(midpoint).subs(Z,q*W),(q,W),(activation,REFERENCE))
    assert 0 < deficit.lo <= deficit.hi < Q(1, 5)
    print(f"Scaled stationary bias in [1/8,1/5], scaled slope in "
          f"[{float(actual.lo):.8f}, {float(actual.hi):.8f}].")
    return deficit,actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-activation",type=Q,default=Q(1, 1000),
                        choices=(Q(1, 1000),Q(1, 200),Q(1, 100),Q(1, 50)))
    args = parser.parse_args()
    activation = Interval(Q(0),args.max_activation)
    offset = Interval(Q(0),Q(1, 2))
    row_loss = Q(1, 5)
    if args.max_activation == Q(1, 1000):
        ratio = Interval(Q(15, 32),Q(17, 32))
        active_bounds = Q(24, 25),Q(13, 12)
        free_amplitude_lo = Q(97, 100)
    elif args.max_activation == Q(1, 50):
        ratio = Interval(Q(39, 100),Q(16, 25))
        offset = Interval(Q(0),Q(51, 100))
        active_bounds = Q(21, 25),Q(137, 100)
        free_amplitude_lo = Q(89, 100)
        row_loss = Q(19, 100)
    else:
        ratio = Interval(Q(21, 50),Q(3, 5))
        active_bounds = Q(89, 100),Q(31, 25)
        free_amplitude_lo = Q(23, 25)
    H,C = row_moments(False,False)
    check_compactness(H,C,activation,ratio,offset,active_bounds,free_amplitude_lo,row_loss)
    h,c,h1,c1 = scaled_row_moments(H,C)
    deficit,slope = check_reference(H,C,h,c,h1,c1,activation)
    count = check_hessian(h1,c1,activation,ratio,offset,deficit,slope)
    print(f"Scaled reciprocal Hessian positive definite on {count} box(es).")
    print(f"Sparse first-cap certificate passed for 0 < q <= {activation.hi}.")


if __name__ == "__main__":
    main()
