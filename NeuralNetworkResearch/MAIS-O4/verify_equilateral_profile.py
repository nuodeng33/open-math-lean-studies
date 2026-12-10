"""Verify the all-sparsity scalar profile of the symmetric equilateral trial."""

from fractions import Fraction as Q
from itertools import product
from math import factorial, prod

import sympy as sp

from exact_support_loss import conditional_output


def chamber_moments(b, q, midpoint, *, off=None, anchor=None):
    """H=E[(D+b)_+^2] and C=E[X(D+b)_+] on one bias chamber."""
    entries = (sp.Integer(1), *(off or (-sp.Rational(1,2), -sp.Rational(1,2))))
    vertex_point = {b:midpoint, **(anchor or {})}
    H = C = sp.Integer(0)
    for support in product((0,1), repeat=3):
        coeffs = tuple(g for g, present in zip(entries,support) if present)
        size = len(coeffs)
        degree = 2+size
        denom = sp.Rational(factorial(degree),2)*prod(coeffs)
        square = own_derivative = sp.Integer(0)
        for mask in product((0,1), repeat=size):
            vertex = b+sum(g*z for g,z in zip(coeffs,mask))
            if vertex.subs(vertex_point) > 0:
                sign = (-1)**(size-sum(mask))
                square += sign*vertex**degree
                if support[0] and mask[0]:
                    own_derivative += sign*degree*vertex**(degree-1)
        weight = q**size*(1-q)**(3-size)
        H += weight*square/denom
        if support[0]:
            C += weight*(own_derivative-square)/(2*denom)
    return sp.expand(H), sp.expand(C)


def transform(poly, variable, x, lo, hi):
    degree = sp.Poly(poly,variable).degree()
    return sp.Poly(sp.cancel((1+x)**degree*poly.subs(variable,(lo+hi*x)/(1+x))),x)


def verify_sign(poly, s, x, sign):
    coefficients = transform(poly,s,x,0,1).all_coeffs()
    assert any(sign*c > 0 for c in coefficients)
    assert all(sign*c >= 0 for c in coefficients)


def verify_ordered_sign_changes(polys, bounds, s, x):
    previous = sp.Integer(1)
    for poly, (lo,hi) in zip(polys,bounds,strict=True):
        lo, hi = sp.Rational(lo,100), sp.Rational(hi,100)
        signs = [
            sp.sign(c) for c in reversed(transform(poly,s,x,0,1).all_coeffs())
            if c != 0
        ]
        assert signs[0] == 1 and signs[-1] == -1
        assert signs.count(1)+signs.count(-1) == len(signs)
        assert all(a >= b for a,b in zip(signs,signs[1:]))
        assert lo < hi < previous and poly.subs(s,lo) > 0 > poly.subs(s,hi)
        previous = lo


def exact_moments(b, q):
    H = C = Q(0)
    coeffs = (Q(1),-Q(1,2),-Q(1,2))
    for support in product((0,1),repeat=3):
        active = tuple(g for g, present in zip(coeffs,support) if present)
        weight = q**len(active)*(1-q)**(3-len(active))
        square, twice_cross = conditional_output(active,b,0 if support[0] else None)
        H += weight*square
        C += weight*twice_cross/2
    return H,C


def check_profile():
    b,q,s,x = sp.symbols("b q s x")
    middle = sp.Rational(1,2)
    low = chamber_moments(b,q,sp.Rational(1,4))
    high = chamber_moments(b,q,sp.Rational(3,4))
    for lhs,rhs in zip(low,high):
        for order in (0,1):
            assert sp.expand((sp.diff(lhs-rhs,b,order)).subs(b,middle)) == 0
    for (H,C), b0 in zip((low,high),(Q(1,4),Q(3,4)),strict=True):
        for q0 in (Q(1,5),Q(1,2),Q(9,10)):
            expected = exact_moments(b0,q0)
            assert tuple(f.subs({b:b0,q:q0}) for f in (H,C)) == expected

    L,R = (sp.expand(2*C.diff(b)*H-C*H.diff(b)) for H,C in (low,high))
    for derivative in (L,R):
        assert sp.Poly(derivative,q).nth(0) == 0
    Lq, Rq = (sp.cancel(f/q).subs(q,1-s) for f in (L,R))
    lpoly = transform(Lq,b,x,0,middle)
    rpoly = transform(Rq,b,x,middle,1)
    assert lpoly.degree() == rpoly.degree() == 9

    verify_sign(lpoly.nth(0),s,x,1)
    verify_ordered_sign_changes(
        [lpoly.nth(j) for j in range(1,10)],
        [(64,65),(56,57),(51,52),(46,47),(42,43),(38,39),(33,34),(28,29),(22,23)],
        s,x,
    )
    verify_ordered_sign_changes(
        [rpoly.nth(j) for j in range(5)],
        [(22,23),(18,19),(13,14),(8,9),(2,3)],
        s,x,
    )
    for j in range(5,10):
        verify_sign(rpoly.nth(j),s,x,-1)
    crossing = 11*s**5-1363*s**4-882*s**3-12294*s*s-1929*s+1097
    assert sp.expand(rpoly.nth(0)-crossing/46080) == 0
    assert sp.expand(lpoly.nth(9)-rpoly.nth(0)) == 0
    assert crossing.subs(s,sp.Rational("0.22851219")) > 0
    assert crossing.subs(s,sp.Rational("0.22851221")) < 0


def check_efficiency_obstructions():
    b, t, x = sp.symbols("b t x")
    half = sp.Rational(1, 2)
    midpoint = sp.Rational(1, 4)

    def check_root_bracket(H, C, lo, hi):
        derivative = 2*C.diff(b)*H-C*H.diff(b)
        assert derivative.subs(b,lo) > 0 > derivative.subs(b,hi)

    # This path agrees to second order with u^2+v^2=1/2.
    H, C = chamber_moments(b, sp.Rational(7, 10), midpoint,
                           off=(-(half+t), -(half-t-2*t*t)), anchor={t:0})
    h, c = H.subs(t,0), C.subs(t,0)
    assert H.diff(t).subs(t,0) == C.diff(t).subs(t,0) == 0
    lo, hi = sp.Rational(447449221,1073741824), sp.Rational(1789796885,4294967296)
    check_root_bracket(h,c,lo,hi)
    curvature = 2*c*C.diff(t,2).subs(t,0)*h-c*c*H.diff(t,2).subs(t,0)
    assert all(a > 0 for a in transform(curvature,b,x,lo,hi).all_coeffs())

    activation = sp.Rational(19, 25)
    H, C = chamber_moments(b, activation, midpoint, off=(-(half+t), -half), anchor={t:0})
    h, c = H.subs(t,0), C.subs(t,0)
    lo, hi = sp.Rational(2091459509,4294967296), sp.Rational(1045729755,2147483648)
    check_root_bracket(h,c,lo,hi)
    slope_num = 2*c*C.diff(t).subs(t,0)*h-c*c*H.diff(t).subs(t,0)
    affine_gap = c*c*h+sp.Rational(3,2)*slope_num-activation**2*h*h/4
    assert all(a < 0 for a in transform(affine_gap,b,x,lo,hi).all_coeffs())


def check_padding_quartic(active, bias):
    from verify_equilateral_tangent_slab import B, U, V, q, row_moments
    from verify_four_line_local_switch import Interval, interval_evaluator, ldlt

    def interval(bounds):
        return Interval(*(Q(int(x.p),int(x.q)) for x in bounds))

    q_box = interval(active)
    scope = {q:q_box,B:interval(bias),U:Interval.point(Q(1,2)),
             V:Interval.point(Q(1,2))}
    H, C = row_moments(True,True)
    evaluate_moments = interval_evaluator(scope)
    length = evaluate_moments(C)/evaluate_moments(H)
    inverse_length = length**(-1)
    a = sp.Symbol("a")
    evaluate = interval_evaluator(scope|{a:length})
    row = q/3-2*a*C+a*a*H
    variables = (a,B,U,V)
    row_grad = [evaluate(row.diff(w)) for w in variables]
    row_hessian = [[evaluate(row.diff(w,t)) for t in variables] for w in variables]
    bias_term = a*(1+H.diff(B,2)/2)-C.diff(B,2)
    bias_grad = [evaluate(bias_term.diff(w)) for w in variables]
    variance = q_box/3-q_box**2/4
    mu = q_box/2
    fourth_moment = q_box/5-mu*q_box+2*q_box*mu**2-3*mu**4
    fourth_scaled = evaluate(H.diff(B,4)-2*C.diff(B,4)/a)
    quartic = variance+Q(3,64)*fourth_moment*fourth_scaled
    quartic_cross = variance/2+Q(9,64)*variance**2*fourth_scaled

    # Three squared lengths, three normalized biases, then two angles
    # scaled by 2/sqrt(3), with the first angle fixed.
    size = 8
    unit = [[int(i==j) for j in range(size)] for i in range(size)]
    angle = [[0]*size,unit[6],unit[7]]
    matrix = [[Interval.point(0) for _ in range(size+3)] for _ in range(size+3)]
    weights = tuple(tuple(Q(value,4) for value in row) for row in ((3,0,3),(0,3,3),(3,3,0)))
    angle_derivatives = ((1,0,-1),(0,-1,1),(-1,1,0))
    for i in range(3):
        jacobian = [unit[i],unit[i+3]]
        for j in range(3):
            if i == j:
                continue
            sign = 1 if (j-i)%3 == 1 else -1
            delta_angle = [angle[j][k]-angle[i][k] for k in range(size)]
            delta_length = [unit[j][k]-unit[i][k] for k in range(size)]
            jacobian.append([d*inverse_length/4+sign*t for d,t in zip(delta_length,delta_angle)])
            scale = row_grad[len(jacobian)-1]
            for k in range(size):
                for l in range(size):
                    length_terms = (3*unit[i][k]*unit[i][l]-unit[i][k]*unit[j][l]
                                    -unit[j][k]*unit[i][l]-unit[j][k]*unit[j][l])
                    mixed_terms = delta_angle[k]*delta_length[l]+delta_length[k]*delta_angle[l]
                    ratio_second = (length_terms*inverse_length**2/8
                                    +sign*mixed_terms*inverse_length/2
                                    -Q(2,3)*delta_angle[k]*delta_angle[l])
                    matrix[k][l] += scale*ratio_second
        for k in range(size):
            for l in range(size):
                matrix[k][l] += sum(jacobian[j][k]*row_hessian[j][h]*jacobian[h][l]
                                    for j in range(4) for h in range(4))
            derivative = variance*sum(bias_grad[j]*jacobian[j][k] for j in range(4))
            for j in range(3):
                matrix[k][size+j] += weights[j][i]*derivative
    for j in range(3):
        for k in range(1,3):
            matrix[5+k][size+j] += variance*angle_derivatives[j][k]*evaluate(bias_term)
        for k in range(size):
            matrix[size+j][k] = matrix[k][size+j]
        for k in range(3):
            matrix[size+j][size+k] = 2*quartic if j==k else quartic_cross
    ldlt(matrix)


def check_padding_stability():
    from verify_four_line_cap import bernstein_lower_bound

    b,q,dummy = sp.symbols("b q dummy")
    chambers = (sp.Rational(1,4),sp.Rational(3,4))
    expected_roots = (
        (("0.57361870","0.57361873"),("0.89859673","0.89859675")),
        (("0.72012310","0.72012313"),("0.91829148","0.91829149")),
    )
    tests = (
        (("0.57361870","0.57361873","0.2568","0.2570",1),),
        (("0.8","0.8","0.5322","0.5323",1),
         ("0.95","0.95","0.6915","0.6917",-1)),
    )
    for midpoint,expected,rectangles in zip(chambers,expected_roots,tests,strict=True):
        H,C = chamber_moments(b,q,midpoint)
        stationary = sp.expand(2*C.diff(b)*H-C*H.diff(b))
        curvature = sp.expand(3*C*(1+H.diff(b,2)/2)-3*H*C.diff(b,2)-4*H)
        stationary_int = sp.Poly(stationary,b,q).clear_denoms()[1].as_expr()
        curvature_int = sp.Poly(curvature,b,q).clear_denoms()[1].as_expr()
        resultant = sp.resultant(stationary_int,curvature_int,b)
        intervals = []
        for factor,_ in sp.factor_list(resultant,q)[1]:
            intervals.extend(interval for interval,_ in sp.Poly(factor,q).intervals(
                eps=sp.Rational(1,10**10),inf=0,sup=1) if interval not in ((0,0),(1,1)))
        assert len(intervals) == len(expected)
        for (lo,hi),(a,z) in zip(sorted(intervals),expected,strict=True):
            assert sp.Rational(a) < lo <= hi < sp.Rational(z)
        for qlo,qhi,blo,bhi,sign in rectangles:
            active = tuple(map(sp.Rational,(qlo,qhi)))
            bias = tuple(map(sp.Rational,(blo,bhi)))
            for point,direction in zip(bias,(1,-1),strict=True):
                polynomial = direction*stationary.subs(b,point)
                assert bernstein_lower_bound(polynomial,(q,dummy),(active,(0,1))) > 0
            assert bernstein_lower_bound(sign*curvature,(q,b),(active,bias)) > 0
        if midpoint > sp.Rational(1,2):
            active = tuple(map(sp.Rational,("0.91829148","0.91829149")))
            bias = tuple(map(sp.Rational,("0.66010210","0.66010213")))
            for point,direction in zip(bias,(1,-1),strict=True):
                polynomial = direction*stationary.subs(b,point)
                assert bernstein_lower_bound(polynomial,(q,dummy),(active,(0,1))) > 0
            cubic = C*H.diff(b,3)-2*H*C.diff(b,3)
            assert bernstein_lower_bound(cubic,(q,b),(active,bias)) > 0
            check_padding_quartic(active,bias)


if __name__ == "__main__":
    check_profile()
    check_efficiency_obstructions()
    check_padding_stability()
    print("equilateral profile, row-efficiency obstructions and padding stability passed")
