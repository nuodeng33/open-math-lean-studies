"""Exact row-gain support bound at the first planar cap in the dense limit."""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import factorial, isqrt, prod

import sympy as sp

from verify_four_line_cap import bernstein_lower_bound
from verify_four_line_local_switch import Interval, interval_evaluator, matrix_at, ldlt


def log_series_upper(value):
    ratio = (value-1)/(value+1)
    last = 11
    partial = sum(ratio**(2*i+1)/(2*i+1) for i in range(last+1))
    tail = ratio**(2*last+3)/((2*last+3)*(1-ratio*ratio))
    return 2*(partial+tail)


@cache
def combined_noise(z):
    if z == 0:
        return Q(0)
    value = 1+z
    doubles = 0
    while value > 2:
        value /= 2
        doubles += 1
    return 1-(log_series_upper(value)+doubles*log_series_upper(Q(2)))/z


def check_length_ratios():
    pending = [((Q(0),Q(1)),(Q(0),Q(1,2)))]
    while pending:
        box = pending.pop()
        (rl,rh),(sl,sh) = box
        if sl > rh:
            continue
        first = max(rl*rl/(4+rl*rl), combined_noise((rl+sl)**2/4))
        middle = max(1/(1+4*rh*rh), combined_noise((1+sl)**2/(4*rh*rh)))
        last = max(1/(1+4*sh*sh), combined_noise((1+rl)**2/(4*sh*sh)))
        if first+middle+last <= Q("1.0015"):
            pending.extend(subdivide(box))
    bound = Q("1.0015")/12-3*Q(1,10000)
    assert bound > Q(1,12)-Q(1,4608)


def subdivide(box):
    d = max(range(len(box)),key=lambda i:box[i][1]-box[i][0])
    lo,hi = box[d]
    assert hi-lo > Q(1,2**20)
    m = (lo+hi)/2
    left,right = list(box),list(box)
    left[d],right[d] = (lo,m),(m,hi)
    return left,right


def check_dense_tangent():
    x,t = sp.symbols("x t")
    A,D = sp.symbols("A D")
    B = x**3*(1-t)**5/60
    C = sp.Rational(1,3)+x*t/2+B/2
    H = sp.Rational(1,3)+x*t+x*x*t*t+x*x/6-B
    gain = C*C/H
    root_x = Interval.point(Q(1,2))
    root_t = Interval(Q("0.47735090424"),Q("0.47735090425"))
    slope = gain.diff(t).subs(x,sp.Rational(1,2))
    assert slope.subs(t,root_t.lo) > 0 > slope.subs(t,root_t.hi)
    evaluate = interval_evaluator({x:root_x,t:root_t})
    value = evaluate(gain)
    assert Q("0.305636802386") < value.lo <= value.hi < Q("0.305636802394")
    tangent = evaluate(-sp.Rational(9,8)*gain.diff(x))
    assert tangent.lo > 0

    # The unrectified gain is at most 1/4+s/[3(1+3s)].
    h0 = value-Q(1,4)-tangent/3
    linear = 3*h0+tangent-Q(1,3)
    assert (linear**2-12*tangent*h0).hi < 0

    denom = 1+8*x*x
    difference = ((A-D/3)*denom+D)*H-denom*C*C
    local = ((Q("0.48"),Q("0.52")),(Q("0.44"),Q("0.52")))
    root_in_local = local[1][0] < root_t.lo < root_t.hi < local[1][1]
    assert local[0][0] < root_x.lo < local[0][1] and root_in_local
    hessian = sp.hessian(difference,(x,t))
    stack = [local]
    while stack:
        box = stack.pop()
        bounds = {A:value,D:tangent,x:Interval(*box[0]),t:Interval(*box[1])}
        try:
            ldlt(matrix_at(hessian, interval_evaluator(bounds)))
        except AssertionError:
            stack.extend(subdivide(box))

    low = sp.Poly(difference.subs({A:value.lo,D:tangent.lo}),x,t)
    high = sp.Poly(difference.subs({A:value.lo,D:tangent.hi}),x,t)
    x_knots = (Q(0),local[0][0],Q(1,2),local[0][1],Q(1))
    t_knots = (Q(0),local[1][0],local[1][1],Q(1))
    pending = []
    for u,v in zip(x_knots,x_knots[1:]):
        for l,r in zip(t_knots,t_knots[1:]):
            if local[0][0] <= u <= v <= local[0][1] and (l,r) == local[1]:
                continue
            pending.append(((u,v),(l,r)))
    while pending:
        box = pending.pop()
        poly = low if box[0][1] <= Q(1,2) else high
        if bernstein_lower_bound(poly,(x,t),box) > 0:
            continue
        pending.extend(subdivide(box))
    return value, evaluate(C/H), root_t/2


def symbolic_conditional(coeffs, bias, own, positive):
    dimension = len(coeffs)
    degree = dimension+2
    denom = sp.Rational(factorial(degree),2)*prod(coeffs)
    square = cross = sp.Integer(0)
    for mask in product((0,1),repeat=dimension):
        vertex = bias+sum(g*z for g,z in zip(coeffs,mask))
        if positive(vertex):
            sign = (-1)**(dimension-sum(mask))
            square += sign*vertex**degree
            if own and mask[0]:
                cross += sign*degree*vertex**(degree-1)
    return square/denom, (cross-square/coeffs[0])/denom if own else sp.Integer(0)


def check_dense_curvature(scale, beta):
    norms = sp.symbols("s0:3")
    biases = sp.symbols("b0:3")
    k,l = sp.symbols("k l")
    grid = 10**20
    norm = Interval(
        Q(isqrt(int(scale.lo*grid*grid)),grid),
        Q(isqrt(int(scale.hi*grid*grid))+1,grid),
    )
    angle = Interval(Q(isqrt(3*grid*grid),grid),Q(isqrt(3*grid*grid)+1,grid))
    bounds = dict.fromkeys(norms,norm) | dict.fromkeys(biases,scale*beta) | {k:angle,l:angle}
    evaluate = interval_evaluator(bounds)

    def positive(vertex):
        interval = evaluate(vertex)
        assert interval.lo*interval.hi > 0
        return interval.lo > 0

    c = lambda t: (1-t*t)/(1+t*t)
    s = lambda t: 2*t/(1+t*t)
    outer = c(k)*c(l)-s(k)*s(l)
    correlations = ((1,c(k),outer),(c(k),1,c(l)),(outer,c(l),1))
    full = sp.Integer(0)
    for i,norm_i in enumerate(norms):
        cross = tuple(norm_i*n*correlations[i][j] for j,n in enumerate(norms) if i != j)
        square, mixed = symbolic_conditional(
            (norm_i**2,*cross), biases[i]-sum(cross)/2, True, positive,
        )
        full += square-mixed
    ldlt(matrix_at(sp.hessian(full,(*norms,*biases,k,l)),evaluate))


def orientation_saving(scale, beta):
    s,b,a = sp.symbols("s b a")
    evaluate = interval_evaluator({b:beta,a:scale})
    q = 1-s

    def positive(vertex):
        value = evaluate(vertex.subs(s,0))
        assert value.lo*value.hi > 0
        return value.lo > 0

    def coefficient(signs):
        off = tuple(sp.Rational(sign,2) for sign in signs)
        coeffs = (sp.Integer(1),*off)
        bias = b-q*sum(off)/2
        total = sp.Integer(0)
        for support in product((0,1),repeat=3):
            active = tuple(g for g,present in zip(coeffs,support) if present)
            square,mixed = symbolic_conditional(active,bias,support[0],positive)
            total += q**len(active)*s**(3-len(active))*(a*a*square-a*mixed)
        return sp.expand(total).coeff(s,2)

    difference = 2*coefficient((-1,1))+coefficient((1,1))-3*coefficient((-1,-1))
    saving = evaluate(sp.factor(difference))
    assert Q("0.0099387") < saving.lo <= saving.hi < Q("0.0099389")


if __name__ == "__main__":
    check_length_ratios()
    value, scale, beta = check_dense_tangent()
    check_dense_curvature(scale,beta)
    orientation_saving(scale,beta)
    print("dense first cap: length exclusion, row tangent, Hessian and orientation splitting passed")
