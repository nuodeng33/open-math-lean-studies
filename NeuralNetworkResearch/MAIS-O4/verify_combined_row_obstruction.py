"""Exact q=.600 obstruction to the full scalar combined row certificate."""

from fractions import Fraction as Q

import sympy as sp

from verify_equilateral_tangent_slab import (
    U, V, B, q, Evaluation, center_models, moving_reference, rational, row_moments,
)
from verify_four_line_local_switch import Interval
from verify_partitioned_weighted_projector import FAR_ERROR, FAR_PROJECTOR_FACTOR
from verify_weighted_integrated_local import positive_on_interval


def trial_gain(H,C,activation,u,v,bias):
    assert max(0,u+v-1)<bias<min(u,v)
    at = dict(zip((U,V,B,q),map(sp.Rational,(u,v,bias,activation))))
    h,c = (Q(sp.cancel(e.subs(at))) for e in (H,C))
    return c*c/h


def verify_obstruction():
    activation = Q(3,5)
    H,C = row_moments(False,False)
    at = {U:sp.Rational(1,2), V:sp.Rational(1,2)}
    h,c = H.subs(at),C.subs(at)
    root = (2*c.diff(B)*h-c*h.diff(B)).subs(q,sp.Rational(activation))
    low,high = Q(29,100),Q(7,20)
    assert positive_on_interval(root,B,(Q(0),low))
    assert positive_on_interval(-root.diff(B),B,(low,high))
    assert positive_on_interval(-root,B,(high,Q(1,2)))
    stationary,model = center_models(H,C,True)
    activation_box = Interval.point(activation)
    beta,A,K,*_ = moving_reference(activation_box,{False:stationary},{False:model},(Q(0),Q(1,2)))

    # Along (u,v)=(1/2+x,1/2-x), p<2/3. Neither positive bonus
    # is active and the balanced correction is flat to second order.
    h_anti = (H.diff(U,2)-H.diff(U,V)).subs(at)
    c_anti = (C.diff(U,2)-C.diff(U,V)).subs(at)
    anti = Evaluation((beta,activation_box)).ratio(rational(
        (2*c*c_anti*h-c*c*h_anti)/(h*h),(B,q)))
    minimum_weight = (Q(9,16)*anti+K/2).lo
    assert minimum_weight>0
    denominator = K.hi-FAR_ERROR*minimum_weight
    assert denominator>0
    minimum_penalty = FAR_PROJECTOR_FACTOR*K.hi/denominator

    # Scale by p/(1-p), then rotate with rational cosine and sine.
    # The two trial rows therefore have exactly complementary efficiencies.
    u,v = Q(1163,2000),Q(7,8)
    p = 1/(1+u*u+v*v)
    scale = p/(1-p)
    u2,v2 = scale*(99*u+20*v)/101,scale*(-20*u+99*v)/101
    p2 = 1/(1+u2*u2+v2*v2)
    assert p+p2==1 and max(p,p2)<Q(2,3)

    first = trial_gain(H,C,activation,u,v,Q(14,25))
    second = trial_gain(H,C,activation,u2,v2,Q(12,25))
    mean2 = (p*(u+v-1))**2+(p2*(u2+v2-1))**2
    imbalance2 = Q(9,4)*(p**4*(u-v)**2+p2**4*(u2-v2)**2)

    # Sum the scalar estimates for these rows with the perfect row p=1.
    # Their p-only balanced term sums to at most zero. Only the perfect
    # row can receive an unbalanced bonus, bounded by B_weight/27 even
    # for the maximum cutoff coefficient tau=3.
    coefficient = minimum_penalty*(1+mean2)-imbalance2-Q(1,27)
    assert coefficient>0
    required = minimum_weight*coefficient
    available = 3*A.hi-activation/3-first-second
    reserve = required-available
    assert reserve>Q(1,5000)
    print("q=.600 scalar obstruction, exact strict reserve > 1/5000")
    print("available upper bound",float(available),"required lower bound",float(required))


if __name__ == "__main__":
    verify_obstruction()
