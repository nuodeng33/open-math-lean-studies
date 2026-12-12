"""Exact moving-reference certificates for several O4 activation bands."""

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from math import ceil, comb
from typing import NamedTuple

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from verify_balanced_row_efficiency import (
    BALANCE_RAMP_WIDTH, BALANCE_WIDTH, verify_balanced_efficiency,
)
from verify_cutoff_weighted_projector import (
    CUTOFF_BONUS, CUTOFF_SCALE, verify_cutoff_weighted_projector,
)
from verify_equilateral_tangent_slab import (
    SHAPE, Uncertified, center_beta, center_models, row_moments, verify_slab,
)
from verify_four_line_local_switch import Interval, ldlt
from verify_partitioned_weighted_projector import (
    MAX_PERFECT_BONUS, partitioned_weighted_multiplier, verify_partitioned_weighted_projector,
)
from verify_weighted_integrated_local import (
    BRIDGE_BIAS_ERROR, CLAMP_BIAS, WeightedBridgeProof, _bernstein_positive, _fraction,
    _shape_coefficients, _shape_value, _substitute_polynomial, _target_numerators,
)


SHAPE_BOX = (
    (Q(-9,500), Q(9,500)),
    (Q(-3,200), Q(1,50)),
    (Q(-3,1000), Q(3,1000)),
)
BIAS_LIMITS = (Q(0), Q(1,2))


class Bridge(NamedTuple):
    activation: tuple
    weighted: bool
    compensation: Q
    slope: Q
    penalty: Q
    tilt: Q
    bias_proxy: tuple
    stationary_chamber: tuple = (Q(33,100),Q(2,5))
    partitioned_projector: bool = False
    perfect_bonus: Q = Q(0)
    perfect_bonus_cutoff: Q | None = None
    balance_amount: Q = Q(0)
    balance_slope: Q = Q(0)
    balance_width: Q = BALANCE_WIDTH
    balance_ramp_width: Q = BALANCE_RAMP_WIDTH
    outer_interval: tuple | None = None
    competitive_efficiency_cap: Q | None = None

    def weight(self, activation):
        return self.compensation+self.slope*(activation-self.activation[0])

    def bias(self, unit_activation):
        return sum(a*unit_activation**i for i,a in enumerate(self.bias_proxy))


COMBINED_ORIGIN_FLOOR = Q(1,100000)
COMBINED_BRIDGE = Bridge(
    (Q(".605"),Q(".61")), True, Q(203,20000), Q(-53,500), Q(33,50), Q(1),
    (Q(148776313547,500000000000), Q(3235163427,500000000000),
     Q(-184329,40000000000), Q(-469233,1000000000000)),
    stationary_chamber=(Q(29,100),Q(7,20)), partitioned_projector=True,
    perfect_bonus=MAX_PERFECT_BONUS, balance_amount=Q(4,3125), balance_slope=Q(-9,200),
    balance_width=Q(1,20),
)


BRIDGES = {
    "capped-combined-lower": Bridge(
        (Q(".600"),Q(".6025")), True, Q(2133,200000), Q(-53,500), Q(701,1000), Q(1),
        (Q(232862568241,800000000000), Q(25911967361,8000000000000),
         Q(-12148029,16000000000000), Q(-2152161,32000000000000)),
        stationary_chamber=(Q(".27"),Q(".35")), partitioned_projector=True,
        perfect_bonus=MAX_PERFECT_BONUS, balance_amount=Q(89,100000), balance_slope=Q(-11,250),
        balance_width=Q(1,20), balance_ramp_width=Q(1,8), competitive_efficiency_cap=Q(".987"),
    ),
    "capped-combined": Bridge(
        (Q(".6025"),Q(".605")), True, Q(13,1250), Q(-1,10), Q(17,25), Q(1),
        (Q(1883624830173,6400000000000), Q(20718564169,6400000000000),
         Q(-30752541,32000000000000), Q(-2152161,32000000000000)),
        stationary_chamber=(Q(".27"),Q(".35")), partitioned_projector=True,
        perfect_bonus=MAX_PERFECT_BONUS, balance_amount=Q(39,50000), balance_slope=Q(-1,25),
        balance_width=Q(1,20), balance_ramp_width=Q(1,8), competitive_efficiency_cap=Q(".987"),
    ),
    "combined-lower": COMBINED_BRIDGE._replace(
        balance_ramp_width=Q(1,8), outer_interval=(Q(".605"),Q(".608")),
    ),
    "combined-upper": COMBINED_BRIDGE._replace(outer_interval=(Q(".608"),Q(".61"))),
    "balanced": Bridge(
        (Q(".61"),Q(".615")), True, Q(193,20000), Q(-121,1000), Q(5,8), Q(1),
        (Q(30401787649,100000000000), Q(12919415223,2000000000000),
         Q(-2406231,400000000000), Q(-425061,1000000000000)),
        stationary_chamber=(Q(29,100),Q(7,20)), partitioned_projector=True,
        balance_amount=Q(1,1000), balance_slope=Q(-3,50),
    ),
    "sparse-cutoff": Bridge(
        (Q(".615"),Q(".616")), True, Q(1809,200000), Q(-13,200), Q(47,80), Q(1),
        (Q(310471143463,1000000000000), Q(1289282339,1000000000000),
         Q(-147959,500000000000)),
        stationary_chamber=(Q(29,100),Q(7,20)), partitioned_projector=True,
        perfect_bonus=CUTOFF_BONUS, perfect_bonus_cutoff=CUTOFF_SCALE,
    ),
    "sparse-bonus": Bridge(
        (Q(".616"),Q(".619")), True, Q(449,50000), Q(-3,25), Q(73,125), Q(1),
        (Q(77940032471,250000000000), Q(1546426813,400000000000),
         Q(-5415651,2000000000000), Q(-82629,1000000000000)),
        stationary_chamber=(Q(29,100),Q(7,20)),
        partitioned_projector=True, perfect_bonus=MAX_PERFECT_BONUS,
    ),
    "sparse-weighted": Bridge(
        (Q(".619"),Q(".62499")), True, Q(431,50000), Q(-3,50), Q(57,100), Q(1),
        (Q(157811703231,500000000000), Q(2890477351,375000000000),
         Q(-2944273,250000000000), Q(-7451,11718750000), Q(321,15625000000)),
        stationary_chamber=(Q(29,100),Q(7,20)),
        partitioned_projector=True,
    ),
    "efficiency-upper": Bridge(
        (Q(".67624"),Q(".69999")), False, Q(4907,1250000), Q(-3,50), Q(5,8), Q(5,4),
        (Q(387805360857,10**12), Q(14614266259,500000000000), Q(-243674729,750000000000),
         Q(-104463,31250000000), Q(88013,46875000000)),
        (Q(37,100),Q(11,25)),
    ),
    "weighted": Bridge(
        (Q(".635"),Q(".64999")), True, Q(3,400), Q(-2,15), Q(3,5), Q(11,10),
        (Q(336117115857,10**12), Q(19101500791,10**12), Q(-30099749,300000000000),
         Q(-83171,12500000000), Q(59161,93750000000)),
    ),
    "efficiency": Bridge(
        (Q(".65"),Q(".67499")), False, Q(11,2000), Q(-3,50), Q(5,8), Q(6,5),
        (Q(355124858799,10**12), Q(94441484017,3000000000000), Q(-162059213,500000000000),
         Q(-3510667,187500000000), Q(112729,31250000000)),
    ),
}


class ExteriorProof(NamedTuple):
    reference: WeightedBridgeProof
    bridge: Bridge
    weighted_deficit_multiplier: Q | None = None

    def fixture(self, qlo, qhi):
        fixture = {**self.reference.fixture(qlo,qhi),
                   "weightedAnisotropy": self.bridge.weighted,
                   "biasTilt": float(self.bridge.tilt),
                   "perfectBonus": float(self.bridge.perfect_bonus)}
        if self.bridge.perfect_bonus_cutoff is not None:
            fixture["perfectBonusCutoff"] = float(self.bridge.perfect_bonus_cutoff)
        if self.bridge.balance_amount:
            origin=self.bridge.activation[0]
            amplitude=[self.bridge.balance_amount+self.bridge.balance_slope*(p-origin)
                       for p in (qlo,qhi)]
            if self.bridge.competitive_efficiency_cap is not None:
                fixture["cappedBalance"] = {
                    "cap": float(self.bridge.competitive_efficiency_cap),
                    "width": float(self.bridge.balance_width),
                    "rampSlope": float(1/self.bridge.balance_ramp_width),
                    "amplitude": [float(min(amplitude)),float(max(amplitude))],
                }
                return fixture
            fixture["balancedEfficiency"] = {
                "width": float(self.bridge.balance_width),
                "rampTop": float((1+self.bridge.balance_ramp_width)/2),
                "rampWidth": float(self.bridge.balance_ramp_width),
                "amplitude": [float(min(amplitude)),float(max(amplitude))],
            }
        return fixture

def verify_reference(bridge, H, C):
    U,V,B,q = SHAPE
    R,x,y = ring("x,y",QQ)
    qlo,qhi = bridge.activation
    activation = QQ.convert(qlo)+QQ.convert(qhi-qlo)*x
    proxy = bridge.bias(x)
    radius = QQ.convert(BRIDGE_BIAS_ERROR)
    at = {U:sp.Rational(1,2),V:sp.Rational(1,2)}
    h,c,hu,cu = (e.subs(at) for e in (H,C,H.diff(U),C.diff(U)))
    hb,cb = h.diff(B),c.diff(B)
    root = 2*cb*h-c*hb

    def evaluate(expression, bias):
        return _substitute_polynomial(expression,(B,q),(bias,activation),R)

    # First select the unique lower-chamber stationary point and enclose it
    # in the proxy tube. This also makes A(proxy) a lower gain bound.
    lower,upper = map(QQ.convert,bridge.stationary_chamber)
    assert _bernstein_positive(evaluate(root,lower*y),x,y)
    assert _bernstein_positive(evaluate(-root,upper+(QQ(1,2)-upper)*y),x,y)
    assert _bernstein_positive(evaluate(-root.diff(B),lower+(upper-lower)*y),x,y)
    assert _bernstein_positive(evaluate(root,proxy-radius),x,y)
    assert _bernstein_positive(evaluate(-root,proxy+radius),x,y)

    bias = proxy+radius*(2*y-1)
    h0,c0,hu0,cu0,hb0,cb0,hub0,cub0 = (evaluate(e,bias) for e in
        (h,c,hu,cu,hb,cb,hu.diff(B),cu.diff(B)))
    a_num,k_num = _target_numerators(h0,c0,hu0,cu0)
    den = h0**2
    k_num_b = -QQ(9,4)*(2*cb0*cu0*h0+2*c0*cub0*h0+2*c0*cu0*hb0
                      -2*c0*cb0*hu0-c0**2*hub0)
    k_derivative = k_num_b*h0-2*k_num*hb0
    for sign in (-1,1):
        assert _bernstein_positive(h0**3+sign*k_derivative,x,y)

    kappa = QQ.convert(bridge.penalty)
    weight = bridge.weight(activation)
    variance = activation/3-activation**2/4
    bonus = QQ.convert(bridge.perfect_bonus)
    cutoff = bridge.perfect_bonus_cutoff
    weighted_multiplier = None
    if bridge.partitioned_projector:
        assert bridge.weighted
        if cutoff is None:
            assert 0<=bridge.perfect_bonus<=MAX_PERFECT_BONUS
            verify_partitioned_weighted_projector()
        else:
            assert cutoff==CUTOFF_SCALE and bridge.perfect_bonus==CUTOFF_BONUS
            rectangles = verify_cutoff_weighted_projector()
            print("cutoff projector certified in",rectangles,"rectangles",flush=True)
        weighted_multiplier = partitioned_weighted_multiplier(bridge.penalty)
        charge = QQ.convert(weighted_multiplier)*weight
        print("partitioned weighted projector certified",flush=True)
    else:
        assert bonus==0 and cutoff is None
        projector = QQ(1,3) if bridge.weighted else QQ(1,2)
        perturbation = QQ(101,18) if bridge.weighted else QQ(7,2)
        charge = perturbation*kappa*weight/(kappa-projector)

    assert bridge.weight(qhi)>0
    amplitude = QQ.zero
    if bridge.balance_amount:
        assert bridge.partitioned_projector and cutoff is None
        assert bridge.balance_amount>0
        assert bridge.balance_amount+bridge.balance_slope*(qhi-qlo)>0
        cap=bridge.competitive_efficiency_cap
        if cap is None:
            verify_balanced_efficiency(bridge.balance_width,bridge.balance_ramp_width)
        else:
            from verify_early_collinear_exclusion import verify_competitive_efficiency_guard

            assert bridge in (BRIDGES["capped-combined-lower"],BRIDGES["capped-combined"])
            assert cap==Q(".987")
            rho=bridge.balance_width
            slope=1/bridge.balance_ramp_width
            ramp_bottom=1-cap/2-Q(1,2)/slope
            ramp_top=1-cap/2+Q(1,2)/slope
            assert 3*(1-rho)>2 and 0<cap-1+rho<1/slope and 2*rho<ramp_bottom
            # The correlated Taylor path lies in u,v in [.4,.6].
            assert max(ramp_top,3*rho)<Q(25,43) and Q(25,33)<1-rho
            verify_competitive_efficiency_guard()
        print("balanced efficiency budget certified",flush=True)
        amplitude=bridge.balance_amount+bridge.balance_slope*(activation-QQ.convert(qlo))
    combined = bool(bridge.balance_amount and bonus)
    origin_floor = QQ.convert(COMBINED_ORIGIN_FLOOR) if combined else QQ.zero
    margins = (
        a_num+k_num/3-(activation/3+(kappa-bonus/81)*weight-amplitude+origin_floor)*den,
        a_num-2*k_num/3-(activation**2/4+kappa*weight/4+2*amplitude)*den,
        k_num-charge*den,
    )
    if combined:
        # With both credits, keep the affine bounds valid when K-nu
        # changes sign. On w<=1/6 the charges vanish and each credit
        # has a quadratic lower bound relative to its origin value.
        w0=QQ(1,6)
        sigma=k_num-variance*den
        intercept=a_num-2*k_num/3-activation**2*den/4
        near_loss=kappa*weight*den+24*bonus*weight*den/81+2*amplitude*den/QQ.convert(bridge.balance_width)
        middle_cost=kappa*weight*den*(1-w0)**2
        far_cost=(kappa*weight/4+2*amplitude)*den
        margins+=(
            2*kappa*weight*den-w0*near_loss,
            2*kappa*weight*den-w0*(near_loss+sigma),
            intercept+QQ(4,5)*sigma-middle_cost,
            intercept+sigma-middle_cost,
            intercept+sigma-far_cost,
        )
    else:
        margins+=(k_num-variance*den,)
    if bridge.balance_amount and not combined:
        # The charges vanish for p>=4/5. The positive credit uses
        # the same small-radius estimate as the compact bonus.
        w0=QQ(1,10)
        sigma=k_num-variance*den
        intercept=a_num-2*k_num/3-activation**2*den/4
        loss=2*amplitude*den/QQ.convert(bridge.balance_width)
        margins+=(
            2*kappa*weight*den-w0*(kappa*weight*den+sigma+loss),
            intercept+QQ(4,5)*sigma-kappa*weight*den*(1-w0)**2,
        )
    elif cutoff is not None:
        # The small-radius lower bound uses the cutoff bonus. On
        # [3/80, 1/2] use p>=4/5 and the decreased mean penalty.
        w0 = QQ(3,80)
        sigma = k_num-variance*den
        intercept = a_num-2*k_num/3-activation**2*den/4
        loss = 2*QQ.convert(cutoff)*bonus*weight*den/81
        margins+=(
            2*kappa*weight*den-w0*(kappa*weight*den+sigma+loss),
            intercept+QQ(4,5)*sigma-kappa*weight*den*(1-w0)**2,
        )
    elif bonus and not combined:
        # For w=sqrt(u^2+v^2)<=1/2, the affine margin is bounded below
        # by its origin margin plus 2*kappa*B*w minus a quadratic term.
        # This inequality pays for the quadratic term on that interval.
        margins+=((3*kappa-8*bonus/27)*weight*den-(k_num-variance*den),)
    if bridge.competitive_efficiency_cap is not None:
        # Verify the affine margin directly on the restricted domain in Node.
        margins=(k_num-charge*den,)
    for margin in margins:
        assert _bernstein_positive(margin,x,y)
    if combined and bridge.competitive_efficiency_cap is None:
        print("combined origin margin exceeds",COMBINED_ORIGIN_FLOOR,flush=True)
    qcenter = (qlo+qhi)/2
    R,w = ring("w",QQ)
    activation = QQ.convert(qcenter)+w
    proxy = bridge.bias((activation-QQ.convert(qlo))/QQ.convert(qhi-qlo))
    h0,c0,hu0,cu0 = (_substitute_polynomial(e,(B,q),(proxy,activation),R)
                     for e in (h,c,hu,cu))
    a_num,k_num = _target_numerators(h0,c0,hu0,cu0)
    terms = tuple(tuple((k,_fraction(a)) for (k,),a in e.items()) for e in (h0**2,a_num,k_num))
    shape = SHAPE_BOX[:2]+((-CLAMP_BIAS,CLAMP_BIAS),)
    return ExteriorProof(WeightedBridgeProof(shape,qcenter,terms),bridge,weighted_multiplier)


def shape_interval_coefficients(grouped, activation, proxy_shift):
    # Retain the common first-order activation dependence of q and the bias.
    remainder = Interval(-BRIDGE_BIAS_ERROR,BRIDGE_BIAS_ERROR)
    remainder += sum((a*activation**i for i,a in enumerate(proxy_shift) if i>=2),Interval.point(0))
    bias = proxy_shift[1]*activation+remainder
    activation_power = [activation**i for i in range(1+max(l for terms in grouped.values() for l,m in terms))]
    bias_power = [bias**i for i in range(1+max(m for terms in grouped.values() for l,m in terms))]
    coefficients = {}
    for e,terms in grouped.items():
        bias_linear = terms.get((0,1),Q(0))
        linear = terms.get((1,0),Q(0))+proxy_shift[1]*bias_linear
        value = terms.get((0,0),Q(0))+linear*activation+bias_linear*remainder
        value += sum((a*activation_power[l]*bias_power[m]
                      for (l,m),a in terms.items() if l+m>=2),Interval.point(0))
        coefficients[e] = value
    return coefficients


def verify_local_shape(coefficients, shape_box=SHAPE_BOX):
    # Euler's identity writes each degree-d term as
    # x^T Hess(P_d)(x) x / (d(d-1)).
    pairs = tuple((i,j) for i in range(3) for j in range(i,3))
    matrix_terms = {pair:{} for pair in pairs}
    for exponents,coefficient in coefficients.items():
        degree = sum(exponents)
        for i,j in pairs:
            scale = exponents[i]*(exponents[j]-int(i==j))
            if scale <= 0:
                continue
            powers = tuple(e-int(i==k)-int(j==k) for k,e in enumerate(exponents))
            matrix_terms[i,j][powers] = coefficient*Q(scale,degree*(degree-1))

    max_degree = [max(e[i] for e in coefficients) for i in range(3)]
    pending = [(tuple(Interval(*span) for span in shape_box),0)]
    while pending:
        box,depth = pending.pop()
        powers = [[span**j for j in range(degree+1)] for span,degree in zip(box,max_degree)]

        def evaluate(terms):
            return sum((a*powers[0][i]*powers[1][j]*powers[2][k]
                        for (i,j,k),a in terms.items()),Interval.point(0))

        matrix = [[None]*3 for _ in range(3)]
        for i,j in pairs:
            matrix[i][j] = matrix[j][i] = evaluate(matrix_terms[i,j])
        try:
            ldlt(matrix)
            continue
        except AssertionError:
            # Away from the center the scalar enclosure can succeed even
            # where this particular integrated matrix cannot be certified.
            if depth>=5 and evaluate(coefficients).lo>0:
                continue
        if depth>=13:
            return False
        axis = max(range(3),key=lambda i:(box[i].hi-box[i].lo)*(3 if i==2 else 1))
        lo,hi = box[axis].lo,box[axis].hi
        mid = (lo+hi)/2
        pending.extend((box[:axis]+(Interval(a,b),)+box[axis+1:],depth+1)
                       for a,b in ((lo,mid),(mid,hi)))
    return True

def verify_even_local_shape(coefficients):
    # Exchange of the partner ratios makes the margin even in x.
    # For z=x^2 in [0,R^2], the angular term a*z dominates a*z^2/R^2.
    assert all(i%2==0 for i,j,k in coefficients)
    angular=coefficients[2,0,0]
    if angular.lo>0:
        radius2=SHAPE_BOX[0][1]**2
        transformed={(i//2,j,k):a for (i,j,k),a in coefficients.items() if (i,j,k)!=(2,0,0)}
        transformed[2,0,0]=transformed.get((2,0,0),Interval.point(0))+angular/radius2
        if verify_local_shape(transformed,((Q(0),radius2),)+SHAPE_BOX[1:]):
            return True
    return verify_local_shape(coefficients)


def verify_local(bridge, H, C):
    U,V,B,q = SHAPE
    R,x,y,t,w,z = ring("x,y,t,w,z",QQ)
    qlo,qhi = bridge.activation
    qcenter = (qlo+qhi)/2
    interval = Interval(qlo-qcenter,qhi-qcenter)
    activation = QQ.convert(qcenter)+w
    width = qhi-qlo
    proxy = tuple(sum(a*comb(j,k)*Q(1,2)**(j-k)/width**k
                      for j,a in enumerate(bridge.bias_proxy) if j>=k)
                  for k in range(len(bridge.bias_proxy)))
    bias = bridge.bias(Interval(Q(0),Q(1)))+Interval(-BRIDGE_BIAS_ERROR,BRIDGE_BIAS_ERROR)
    max_x,max_y,_ = (max(map(abs,span)) for span in SHAPE_BOX)
    assert max_x+max_y<Q(1,2)
    if bridge.balance_amount:
        p_lo=1/(1+2*(Q(1,2)+max_x+max_y)**2)
        p_hi=1/(1+2*(Q(1,2)-max_x-max_y)**2)
        ramp_top=(1+bridge.balance_ramp_width)/2
        if bridge.competitive_efficiency_cap is not None:
            ramp_top+=(1-bridge.competitive_efficiency_cap)/2
        assert p_lo>=max(ramp_top,3*bridge.balance_width) and p_hi<=1-bridge.balance_width
    assert bias.lo>CLAMP_BIAS+max(bridge.tilt,2-bridge.tilt)*max_y
    assert bias.hi+CLAMP_BIAS+max_x+abs(bridge.tilt-1)*max_y<Q(1,2)

    bstar = QQ.convert(proxy[0])+z
    half = QQ(1,2)
    u,v = half+x+y,half-x+y
    arguments = (u,v,bstar+QQ.convert(bridge.tilt)*y+t,activation)
    reference = (half,half,bstar,activation)
    h_expr,c_expr = sp.cancel(U*V*H),sp.cancel(U*V*C)
    h,c = (_substitute_polynomial(e,SHAPE,arguments,R) for e in (h_expr,c_expr))
    hs,cs,hu,cu = (4*_substitute_polynomial(e,SHAPE,reference,R)
                   for e in (h_expr,c_expr,h_expr.diff(U),c_expr.diff(U)))
    a_num,k_num = _target_numerators(hs,cs,hu-2*hs,cu-2*cs)
    d = 1+u**2+v**2
    kappa = QQ.convert(bridge.penalty)
    square_mean = (u+v-1)**2
    power = 4 if bridge.weighted else 2
    correction = (QQ(9,4)*(u-v)**2-kappa*d**2*square_mean if bridge.weighted
                  else (u-v)**2-kappa*square_mean)
    target = a_num*d**power+k_num*(d**(power-1)-QQ(2,3)*d**power)
    target += bridge.weight(activation)*correction*hs**2
    margin = target*u*v*h-d**power*hs**2*c**2

    linear = defaultdict(lambda:R.zero)
    grouped = defaultdict(dict)
    for (i,j,k,l,m),a in margin.items():
        if i+j+k<=1:
            linear[i,j,k] += a*w**l*z**m
        else:
            grouped[i,j,k][l,m] = _fraction(a)
    stationary = 2*cs.diff(z)*hs-cs*hs.diff(z)
    t_linear = -(QQ(3,2)**power/16)*hs*cs*stationary
    assert linear[0,0,0] == linear[1,0,0] == R.zero
    assert linear[0,0,1] == t_linear
    assert linear[0,1,0] == QQ.convert(bridge.tilt)*t_linear

    check_shape=verify_even_local_shape if bridge.balance_amount and bridge.perfect_bonus else verify_local_shape
    pending = [(qlo,qhi,0)]
    accepted = []
    while pending:
        a,b,depth = pending.pop()
        active_interval = Interval(a-qcenter,b-qcenter)
        if check_shape(shape_interval_coefficients(grouped,active_interval,proxy)):
            accepted.append((a,b))
        else:
            assert depth<7,"local moving-bridge activation interval unresolved"
            mid = (a+b)/2
            pending.extend(((mid,b,depth+1),(a,mid,depth+1)))
    assert accepted[0][0]==qlo and accepted[-1][1]==qhi
    assert all(a[1]==b[0] for a,b in zip(accepted,accepted[1:]))
    print("moving local shape certified in",len(accepted),"activation slabs",flush=True)

    # The bias-clamp sign uses the full correlated proxy polynomial.
    bias_fit = sum(QQ.convert(a)*w**i for i,a in enumerate(proxy))
    clamp_arguments = (u,v,bias_fit+z+QQ.convert(bridge.tilt)*y+t,activation)
    h,c = (_substitute_polynomial(e,SHAPE,clamp_arguments,R) for e in (h_expr,c_expr))
    sign = 2*c.diff(t)*h-c*h.diff(t)
    sign = R.from_dict({e:a for e,a in sign.items() if sum(e[:3])})
    x_box,y_box = (Interval(*span) for span in SHAPE_BOX[:2])
    coefficients = _shape_coefficients(sign,w,z,interval)
    lo,hi = (Interval.point(a) for a in SHAPE_BOX[2])
    assert _shape_value(coefficients,(x_box,y_box,lo)).lo>0
    assert _shape_value(coefficients,(x_box,y_box,hi)).hi<0
    assert _shape_value(_shape_coefficients(sign.diff(t),w,z,interval),
                        (x_box,y_box,Interval(-CLAMP_BIAS,CLAMP_BIAS))).hi<0


def verify_exterior(bridge, proof, H, C, jobs, max_width):
    qlo,qhi = bridge.activation
    stationary,models = center_models(H,C,True)
    stationary,models = {False:stationary},{False:models}
    qcenter = (qlo+qhi)/2
    beta = center_beta(qcenter,stationary,BIAS_LIMITS)
    reference = (Q(1,2),Q(1,2),(beta.lo+beta.hi)/2,qcenter)
    local_box = [[float(a),float(b)] for a,b in proof.reference.shape_box]
    start,end = bridge.outer_interval or bridge.activation
    assert qlo<=start<end<=qhi
    n = ceil((end-start)/max_width)
    step = (end-start)/n
    slabs = [(start+i*step,start+(i+1)*step) for i in range(n)]

    def certify(slab):
        pending = [slab]
        accepted = []
        while pending:
            lo,hi = pending.pop()
            try:
                verify_slab(lo,hi,stationary,models,BIAS_LIMITS,({},reference,None),
                            upper_hinge=False,cross_hinge=False,polynomial_local=True,
                            row_efficiency=True,nonnegative_offset=True,bias_tilt=Q(0),
                            tied_ratio_cap=Q(7),anisotropy=bridge.compensation,
                            anisotropy_penalty=bridge.penalty,activation_polynomial=True,
                            anisotropy_slope=bridge.slope,anisotropy_origin=qlo,
                            weighted_anisotropy=bridge.weighted,integrated_local=local_box,
                            weighted_bridge=proof, weighted_deficit_multiplier=proof.weighted_deficit_multiplier)
            except Uncertified:
                if hi-lo<=Q(1,2**20):
                    raise
                mid = (lo+hi)/2
                pending.extend(((mid,hi),(lo,mid)))
            else:
                accepted.append((lo,hi))
        return accepted

    with ThreadPoolExecutor(max_workers=jobs) as work:
        accepted = [span for batch in work.map(certify,slabs) for span in batch]
    assert accepted[0][0]==start and accepted[-1][1]==end
    assert all(a[1]==b[0] for a,b in zip(accepted,accepted[1:]))
    print("complete slab cover",start,end,"slabs",len(accepted),flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bridge",choices=BRIDGES)
    parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--width",type=Q,default=Q(1,1000))
    options=parser.parse_args()
    if options.jobs<1 or options.width<=0:
        parser.error("--jobs and --width must be positive")
    bridge=BRIDGES[options.bridge]
    H,C=row_moments(False,False)
    proof=verify_reference(bridge,H,C)
    if bridge.competitive_efficiency_cap is None:
        print("moving bias root, affine bound and aggregate charge certified",flush=True)
    else:
        print("moving bias root and aggregate charge certified",flush=True)
    verify_local(bridge,H,C)
    print("moving bias clamp certified",flush=True)
    verify_exterior(bridge,proof,H,C,options.jobs,options.width)


if __name__=="__main__":
    main()
