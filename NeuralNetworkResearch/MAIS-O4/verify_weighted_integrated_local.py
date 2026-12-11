"""Exact integrated-Hessian certificate for the weighted q=0.625 anchor."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb
from typing import NamedTuple

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from verify_four_line_local_switch import Interval, ldlt


ACTIVATION = (Fraction("0.62499"), Fraction("0.62501"))
BIAS_ROOT = (Fraction("0.32330"), Fraction("0.32336"))
COMPENSATION = Fraction(33, 4000)
MEAN_PENALTY = Fraction(29, 50)
SHAPE_BOX = (
    (Fraction(-3, 250), Fraction(3, 250)),
    (Fraction(-3, 200), Fraction(1, 50)),
    (Fraction(-1, 500), Fraction(1, 500)),
)


def positive_on_interval(expr, variable, endpoints):
    """Certify positivity by a rational half-line polynomial substitution."""
    lo, hi = map(sp.Rational, endpoints)
    poly = sp.Poly(expr, variable)
    z = sp.Dummy("z")
    transformed = sp.Poly(
        sum(c * (lo + hi*z)**i * (1 + z)**(poly.degree() - i)
            for (i,), c in poly.terms()),
        z,
    )
    return (all(c >= 0 for c in transformed.all_coeffs())
            and transformed.eval(0) > 0 and poly.eval(hi) > 0)


def verify_weighted_integrated_local(H, C, variables):
    """Verify and return the exact local shape box for the lower row chamber."""
    U, V, B, q = variables
    R, x, y, t, qshift, bshift = ring("x,y,t,qshift,bshift", QQ)
    half = QQ(1, 2)
    qcenter = sum(ACTIVATION) / 2
    bcenter = sum(BIAS_ROOT) / 2
    bstar = QQ.convert(bcenter) + bshift
    activation = QQ.convert(qcenter) + qshift
    equations = (half + x + y, half - x + y, bstar + y + t, activation)
    reference = (half, half, bstar, activation)

    def substitute(expr, arguments):
        poly = sp.Poly(sp.cancel(expr), *variables)
        powers = [[a**i for i in range(poly.degree(v)+1)]
                  for a, v in zip(arguments, variables, strict=True)]
        result = R.zero
        for indices, coefficient in poly.terms():
            term = R.ground_new(QQ.convert(coefficient))
            for axis, power in enumerate(indices):
                term *= powers[axis][power]
            result += term
        return result

    # The score has the lower-hinge formula throughout this box.
    x_max, y_max, t_max = (max(map(abs, endpoints)) for endpoints in SHAPE_BOX)
    assert BIAS_ROOT[0] > y_max + t_max
    assert BIAS_ROOT[1] + x_max + t_max < Fraction(1, 2)
    assert x_max + y_max < Fraction(1, 2)
    at_equilateral = {U: sp.Rational(1, 2), V: sp.Rational(1, 2)}
    H0, C0 = H.subs(at_equilateral), C.subs(at_equilateral)
    stationary = 2*C0.diff(B)*H0 - C0*H0.diff(B)
    assert positive_on_interval(stationary.subs(B, sp.Rational(BIAS_ROOT[0])), q, ACTIVATION)
    assert positive_on_interval(-stationary.subs(B, sp.Rational(BIAS_ROOT[1])), q, ACTIVATION)

    h_expr, c_expr = sp.cancel(U*V*H), sp.cancel(U*V*C)
    h, c = substitute(h_expr, equations), substitute(c_expr, equations)
    Hstar, Cstar = 4*substitute(h_expr, reference), 4*substitute(c_expr, reference)
    Hu = 4*substitute(sp.diff(h_expr, U), reference) - 2*Hstar
    Cu = 4*substitute(sp.diff(c_expr, U), reference) - 2*Cstar
    u, v = equations[:2]
    gap = _weighted_gap(h,c,Hstar,Cstar,Hu,Cu,u,v,QQ.convert(COMPENSATION))

    # The constant term is identically zero. Linear terms vanish at the bias root.
    root_polynomial = substitute(stationary, reference)
    linear = defaultdict(lambda: R.zero)
    for (i,j,k,m,n), coefficient in gap.items():
        if i+j+k <= 1:
            linear[i,j,k] += coefficient*qshift**m*bshift**n
    assert linear[0,0,0] == R.zero
    for e in ((1,0,0), (0,1,0), (0,0,1)):
        assert linear[e].div(root_polynomial)[1] == R.zero

    q_box = Interval(ACTIVATION[0]-qcenter, ACTIVATION[1]-qcenter)
    b_box = Interval(BIAS_ROOT[0]-bcenter, BIAS_ROOT[1]-bcenter)
    qp = [q_box**i for i in range(gap.degree(qshift)+1)]
    bp = [b_box**i for i in range(gap.degree(bshift)+1)]
    coefficients = defaultdict(lambda: Interval.point(0))
    for (i,j,k,m,n), coefficient in gap.items():
        if i+j+k >= 2:
            coefficients[i,j,k] += Fraction(int(coefficient.numerator),
                                             int(coefficient.denominator))*qp[m]*bp[n]

    # For each homogeneous term P_d, Euler's identity gives
    # P_d(s) = s^T Hess(P_d)(s) s / (d(d-1)).
    powers = [[Interval(*span)**i for i in range(max(e[axis] for e in coefficients)+1)]
              for axis, span in enumerate(SHAPE_BOX)]
    matrix = [[Interval.point(0) for _ in range(3)] for _ in range(3)]
    for exponents, coefficient in coefficients.items():
        degree = sum(exponents)
        for i,j in product(range(3), repeat=2):
            scale = exponents[i]*(exponents[j]-int(i==j))
            if scale <= 0:
                continue
            term = coefficient*Fraction(scale, degree*(degree-1))
            for k in range(3):
                term *= powers[k][exponents[k]-int(i==k)-int(j==k)]
            matrix[i][j] += term
    ldlt(matrix)
    return [[float(a),float(b)] for a,b in SHAPE_BOX]


BRIDGE_ACTIVATION = (Fraction("0.62501"), Fraction("0.63499"))
BRIDGE_SLOPE = Fraction(-3, 40)
BRIDGE_BIAS_ERROR = Fraction(1, 10**6)
BRIDGE_BIAS_COEFFICIENTS = (
    Fraction(1616659, 5000000), Fraction(25651, 20000), Fraction(-2, 5),
)
BRIDGE_SHAPE_BOX = (
    (Fraction(-9, 500), Fraction(9, 500)),
    (Fraction(-3, 200), Fraction(1, 50)),
    (Fraction(-3, 1000), Fraction(3, 1000)),
)
CLAMP_BIAS = Fraction(1, 25)


def bridge_weight(activation):
    return COMPENSATION + BRIDGE_SLOPE*(activation - Fraction(5, 8))


def bias_curve(activation):
    offset = activation - Fraction(5, 8)
    b0, b1, b2 = BRIDGE_BIAS_COEFFICIENTS
    return b0 + b1*offset + b2*offset**2


def _substitute_polynomial(expression, variables, arguments, target_ring):
    polynomial = sp.Poly(sp.cancel(expression), *variables)
    powers = [[arg**i for i in range(polynomial.degree(var)+1)]
              for arg, var in zip(arguments, variables, strict=True)]
    result = target_ring.zero
    for exponents, coefficient in polynomial.terms():
        term = target_ring.ground_new(QQ.convert(coefficient))
        for axis, power in enumerate(exponents):
            term *= powers[axis][power]
        result += term
    return result


def _target_numerators(H, C, Hu, Cu):
    return C**2*H, -QQ(9, 4)*(2*C*Cu*H-C**2*Hu)


def _weighted_gap(h, c, H, C, Hu, Cu, u, v, weight):
    a_num, k_num = _target_numerators(H,C,Hu,Cu)
    d = 1 + u**2 + v**2
    correction = QQ(9, 4)*(u-v)**2 - QQ.convert(MEAN_PENALTY)*d**2*(u+v-1)**2
    target = a_num*d**4 + k_num*(d**3-QQ(2,3)*d**4) + weight*H**2*correction
    return target*u*v*h - d**4*H**2*c**2


def _bernstein_positive(polynomial, x, y):
    """Check all Bernstein coefficients of a polynomial on the unit square."""
    n, m = polynomial.degree(x), polynomial.degree(y)
    along_x = [[sum(polynomial.get((k,j),QQ.zero)*QQ(comb(i,k),comb(n,k))
                    for k in range(i+1)) for j in range(m+1)] for i in range(n+1)]
    return all(sum(along_x[i][k]*QQ(comb(j,k),comb(m,k)) for k in range(j+1)) > 0
               for i in range(n+1) for j in range(m+1))


def _verify_bridge_reference(H, C, variables):
    U,V,B,q = variables
    R,x,y = ring("x,y",QQ)
    qlo,qhi = BRIDGE_ACTIVATION
    activation = QQ.convert(qlo)+QQ.convert(qhi-qlo)*x
    proxy = bias_curve(activation)
    radius = QQ.convert(BRIDGE_BIAS_ERROR)
    half = sp.Rational(1,2)
    reference = {U:half,V:half}
    h,c,hu,cu = (e.subs(reference) for e in (H,C,H.diff(U),C.diff(U)))
    h_b,c_b = h.diff(B),c.diff(B)
    stationary = 2*c_b*h-c*h_b

    def evaluate(expression,b):
        return _substitute_polynomial(expression,(B,q),(b,activation),R)

    # These signs select a unique bias root in the whole lower chamber.
    assert _bernstein_positive(evaluate(stationary,QQ(3,10)*y),x,y)
    assert _bernstein_positive(evaluate(-stationary,QQ(7,20)+QQ(3,20)*y),x,y)
    assert _bernstein_positive(evaluate(-stationary.diff(B),QQ(3,10)+QQ(1,20)*y),x,y)
    assert _bernstein_positive(evaluate(stationary,proxy-radius),x,y)
    assert _bernstein_positive(evaluate(-stationary,proxy+radius),x,y)

    b = proxy+radius*(2*y-1)
    Ht,Ct,Hut,Cut,Hb,Cb,Hub,Cub = (evaluate(e,b) for e in
        (h,c,hu,cu,h_b,c_b,hu.diff(B),cu.diff(B)))
    a_num,k_num = _target_numerators(Ht,Ct,Hut,Cut)
    k_num_b = -QQ(9,4)*(2*Cb*Cut*Ht+2*Ct*Cub*Ht+2*Ct*Cut*Hb
                       -2*Ct*Cb*Hut-Ct**2*Hub)
    k_derivative_num = k_num_b*Ht-2*k_num*Hb
    assert _bernstein_positive(Ht**3-k_derivative_num,x,y)
    assert _bernstein_positive(Ht**3+k_derivative_num,x,y)

    # Affine gain <= mu^2 + nu*p.  For m=u+v-1 nonpositive use
    # p^2*m^2 <= p. For m nonnegative use p^2*m^2 <= 1/4.
    den = Ht**2
    mean_sq = activation**2/4
    variance = activation/3-mean_sq
    kappa = QQ.convert(MEAN_PENALTY)
    weight = bridge_weight(activation)
    affine_margins = (
        a_num + k_num/3 - (activation/3+kappa*weight)*den,
        a_num - 2*k_num/3 - (mean_sq+kappa*weight/4)*den,
        k_num - variance*den,
        k_num - QQ(101,18)*kappa*weight/(kappa-QQ(1,3))*den,
    )
    assert all(_bernstein_positive(margin,x,y) for margin in affine_margins)


def _fraction(number):
    return Fraction(int(number.numerator),int(number.denominator))


def _shape_coefficients(polynomial, qshift, bias_error, q_interval):
    """Evaluate the activation and bias-error coefficients by exact intervals."""
    qp = [q_interval**i for i in range(max(0,polynomial.degree(qshift))+1)]
    bias = Interval(-BRIDGE_BIAS_ERROR,BRIDGE_BIAS_ERROR)
    bp = [bias**i for i in range(max(0,polynomial.degree(bias_error))+1)]
    coefficients = defaultdict(lambda:Interval.point(0))
    for (i,j,k,l,m),a in polynomial.items():
        coefficients[i,j,k] += _fraction(a)*qp[l]*bp[m]
    return coefficients


def _shape_value(coefficients, box):
    if not coefficients:
        return Interval.point(0)
    powers = [[interval**i for i in range(max(e[axis] for e in coefficients)+1)]
              for axis,interval in enumerate(box)]
    return sum((a*powers[0][i]*powers[1][j]*powers[2][k]
                for (i,j,k),a in coefficients.items()),Interval.point(0))


def _verify_integrated_matrix(coefficients):
    matrix = [[defaultdict(lambda:Interval.point(0)) for _ in range(3)] for _ in range(3)]
    for exponents,coefficient in coefficients.items():
        degree = sum(exponents)
        for i,j in product(range(3),repeat=2):
            scale = exponents[i]*(exponents[j]-int(i==j))
            if scale > 0:
                powers = tuple(exponents[k]-int(i==k)-int(j==k) for k in range(3))
                matrix[i][j][powers] += coefficient*Fraction(scale,degree*(degree-1))

    pending = [(tuple(Interval(*span) for span in BRIDGE_SHAPE_BOX),0)]
    while pending:
        box,depth = pending.pop()
        try:
            ldlt([[_shape_value(entry,box) for entry in row] for row in matrix])
        except AssertionError:
            assert depth < 7, "weighted bridge integrated matrix"
            axis = max(range(3),key=lambda i:(box[i].hi-box[i].lo)*(3 if i==2 else 1))
            lo,hi = box[axis].lo,box[axis].hi
            mid = (lo+hi)/2
            pending.extend((box[:axis]+(Interval(a,b),)+box[axis+1:],depth+1)
                           for a,b in ((lo,mid),(mid,hi)))


class WeightedBridgeProof(NamedTuple):
    shape_box: tuple
    reference_center: Fraction
    bias_curve_polynomials: tuple

    def fixture(self,qlo,qhi):
        """Return compact interval coefficients in a unit activation variable."""
        center = (qlo+qhi)/2-self.reference_center
        radius = (qhi-qlo)/2
        arrays = []
        for terms in self.bias_curve_polynomials:
            coefficients = [Fraction(0)]*(max(k for k,a in terms)+1)
            for k,a in terms:
                for i in range(k+1):
                    coefficients[i] += a*comb(k,i)*center**(k-i)*radius**i
            # The activation parameter belongs to [-1,1].
            tail = sum(map(abs,coefficients[4:]))
            arrays.append([[float(coefficients[0]-tail),float(coefficients[0]+tail)],
                           *[[float(c),float(c)] for c in coefficients[1:4]]])
        return {"coefficients":arrays,"activationRadius":float(radius),
                "biasError":float(BRIDGE_BIAS_ERROR)}


def verify_weighted_bridge(H,C,variables):
    """Prove the moving local and affine row comparisons on the fixed bridge."""
    _verify_bridge_reference(H,C,variables)
    U,V,B,q = variables
    R,x,y,t,w,z = ring("x,y,t,w,z",QQ)
    qcenter = sum(BRIDGE_ACTIVATION)/2
    activation = QQ.convert(qcenter)+w
    bstar = bias_curve(activation)+z
    u,v = QQ(1,2)+x+y,QQ(1,2)-x+y
    reference = (QQ(1,2),QQ(1,2),bstar,activation)
    arguments = (u,v,bstar+y+t,activation)

    b_lo,b_hi = (bias_curve(a) for a in BRIDGE_ACTIVATION)
    assert BRIDGE_BIAS_COEFFICIENTS[1]+2*BRIDGE_BIAS_COEFFICIENTS[2]*(BRIDGE_ACTIVATION[1]-Fraction(5,8)) > 0
    b_lo -= BRIDGE_BIAS_ERROR
    b_hi += BRIDGE_BIAS_ERROR
    max_x,max_y,_ = (max(map(abs,span)) for span in BRIDGE_SHAPE_BOX)
    assert max_x+max_y < Fraction(1,2)
    assert b_lo > max_y+CLAMP_BIAS
    assert b_hi+max_x+CLAMP_BIAS < Fraction(1,2)

    h_expr,c_expr = sp.cancel(U*V*H),sp.cancel(U*V*C)
    h,c = (_substitute_polynomial(e,variables,arguments,R) for e in (h_expr,c_expr))
    Hs,Cs,Hu,Cu = (4*_substitute_polynomial(e,variables,reference,R)
                   for e in (h_expr,c_expr,h_expr.diff(U),c_expr.diff(U)))
    Hu -= 2*Hs
    Cu -= 2*Cs
    gap = _weighted_gap(h,c,Hs,Cs,Hu,Cu,u,v,bridge_weight(activation))
    stationary = 2*Cs.diff(z)*Hs-Cs*Hs.diff(z)
    linear = defaultdict(lambda:R.zero)
    higher = {}
    for e,a in gap.items():
        i,j,k,l,m = e
        if i+j+k <= 1:
            linear[i,j,k] += a*w**l*z**m
        else:
            higher[e] = a
    # The t derivative is the stationary polynomial times the positive
    # clearing factor and -Cs/Hs. The u and v derivatives vanish by tangency.
    expected = -QQ(81,256)*Hs*Cs*stationary
    assert linear[0,0,0] == linear[1,0,0] == R.zero
    assert linear[0,1,0] == linear[0,0,1] == expected
    q_interval = Interval(*(a-qcenter for a in BRIDGE_ACTIVATION))
    _verify_integrated_matrix(_shape_coefficients(R.from_dict(higher),w,z,q_interval))

    # The local shape margin is independent of the bias. The score gain
    # increases up to the core on the left and decreases past it on the right.
    sign = 2*c.diff(t)*h-c*h.diff(t)
    sign = R.from_dict({e:a for e,a in sign.items() if sum(e[:3])})
    x_box,y_box = (Interval(*span) for span in BRIDGE_SHAPE_BOX[:2])
    sign_coefficients = _shape_coefficients(sign,w,z,q_interval)
    left,right = (Interval.point(a) for a in SHAPE_BOX[2])
    assert _shape_value(sign_coefficients,(x_box,y_box,left)).lo > 0
    assert _shape_value(sign_coefficients,(x_box,y_box,right)).hi < 0
    assert _shape_value(_shape_coefficients(sign.diff(t),w,z,q_interval),
                        (x_box,y_box,Interval(-CLAMP_BIAS,CLAMP_BIAS))).hi < 0

    A_num,K_num = _target_numerators(Hs,Cs,Hu,Cu)
    terms = tuple(tuple((e[3],_fraction(a)) for e,a in polynomial.items() if not e[4])
                  for polynomial in (Hs**2,A_num,K_num))
    shape = BRIDGE_SHAPE_BOX[:2]+((-CLAMP_BIAS,CLAMP_BIAS),)
    return WeightedBridgeProof(shape,qcenter,terms)
