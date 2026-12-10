"""Rational interval curvature check for the scaled reciprocal row difference."""

from fractions import Fraction as Q

import sympy as sp

from verify_four_line_local_switch import Interval, ldlt


B, U, V, Z, q = sp.symbols("b u v z q")


def scaled_row_moments(H,C):
    """Substitute B=q*z and factor the first two powers of q out of the moments."""
    h,c = (sp.cancel(expr.subs(B,q*Z)/q) for expr in (H,C))
    h1,c1 = (sp.cancel((expr-sp.Rational(1, 3))/q) for expr in (h,c))
    return h,c,h1,c1


def potential(u):
    return (4*u*u-1)/(4*u*u+1)


def check_hessian(h1,c1,activation,ratio,offset,gain_deficit,scaled_slope,*,bisect_activation=False):
    """Certify the scaled reciprocal Hessian and return the number of boxes."""
    from verify_equilateral_tangent_slab import Evaluation, recenter, to_poly

    def pair_loss(x):
        return x*x/3-x**3/6

    # The q=0 terms are isolated before interval evaluation.
    leading = pair_loss(U)+pair_loss(V)+Z*Z
    remainder = sp.cancel((h1-2*c1-leading)/q)
    weight = potential(U)+potential(V)
    corrections = (remainder/3-c1*c1,-h1,weight*h1)
    variables = (U,V,Z,q)
    boxes = (ratio,ratio,offset,activation)
    axes = tuple(i for i in range(4 if bisect_activation else 3) if boxes[i].lo<boxes[i].hi)
    budget = 256 if bisect_activation else 32
    center = tuple((box.lo+box.hi)/2 for box in boxes)

    def model(expr):
        numerator,denominator = sp.fraction(sp.cancel(expr))
        constant,factors = sp.factor_list(denominator,*variables)
        shifted = recenter(to_poly(numerator,variables),center)
        return shifted,Q(constant),[
            (recenter(to_poly(factor,variables),center),power) for factor,power in factors
        ]

    def evaluate_model(evaluate,entry):
        numerator,constant,factors = entry
        denominator = Interval.point(constant)
        for factor,power in factors:
            denominator *= evaluate.poly(factor)**power
        return evaluate.poly(numerator)/denominator

    coefficients = {
        (i,j): [model(sp.diff(expr,x,y)) for expr in corrections]
        for i,x in enumerate(variables[:3]) for j,y in enumerate(variables[i:3],i)
    }
    def potential_second(u):
        return 16*(1-12*u*u)/(1+4*u*u)**3

    def potential_curvature(axis):
        # The third derivative has the sign of 4*u^2 - 1 at positive u.
        ends = potential_second(axis.lo),potential_second(axis.hi)
        low = -4 if axis.lo <= Q(1, 2) <= axis.hi else min(ends)
        return Interval(low,max(ends))

    pending = [boxes]
    accepted = 0
    while pending:
        box = pending.pop()
        evaluate = Evaluation(tuple(axis-x for axis,x in zip(box,center,strict=True)))
        hessian = [[Interval.point(0) for _ in range(3)] for _ in range(3)]
        for (i,j),terms in coefficients.items():
            base,loss_part,slope_part = (evaluate_model(evaluate,entry) for entry in terms)
            value = box[3]*(base+gain_deficit*loss_part+scaled_slope*slope_part)
            if i == j:
                if i < 2:
                    u = box[i]
                    value += (Q(2, 3)-u+scaled_slope*potential_curvature(u))/3
                else:
                    value += Q(2, 3)
            hessian[i][j] = hessian[j][i] = value
        try:
            ldlt(hessian)
        except AssertionError:
            axis = max(axes,key=lambda i:((box[i].hi-box[i].lo)/(boxes[i].hi-boxes[i].lo), i==3))
            lo,hi = box[axis].lo,box[axis].hi
            mid = (lo+hi)/2
            assert accepted+len(pending) < budget-1, "scaled local Hessian did not close"
            for interval in (Interval(lo,mid),Interval(mid,hi)):
                pending.append(box[:axis]+(interval,)+box[axis+1:])
        else:
            accepted += 1
    return accepted
