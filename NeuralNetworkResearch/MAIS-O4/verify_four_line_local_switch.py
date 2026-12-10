"""Rational interval certificate for the local four-line angle transition."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import ceil, floor

import sympy as sp


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    @classmethod
    def point(cls, value):
        return cls(Q(value), Q(value))

    @classmethod
    def of(cls, value):
        return value if isinstance(value, cls) else cls.point(value)

    @classmethod
    def enclose(cls, lo, hi):
        # Outward rational rounding controls denominator growth in LDLᵀ.
        scale = 10**30
        return cls(Q(floor(lo*scale),scale),Q(ceil(hi*scale),scale))

    def __add__(self, other):
        other = self.of(other)
        return self.enclose(self.lo+other.lo,self.hi+other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi,-self.lo)

    def __sub__(self, other):
        return self + -self.of(other)

    def __rsub__(self, other):
        return self.of(other) + -self

    def __mul__(self, other):
        other = self.of(other)
        corners = [a*b for a,b in product((self.lo,self.hi),(other.lo,other.hi))]
        return self.enclose(min(corners),max(corners))

    __rmul__ = __mul__

    def __pow__(self, exponent):
        if exponent < 0:
            assert self.lo*self.hi > 0
            return self.enclose(1/self.hi,1/self.lo)**(-exponent)
        if exponent % 2:
            return self.enclose(self.lo**exponent,self.hi**exponent)
        if exponent == 0:
            return Interval.point(1)
        lower = 0 if self.lo <= 0 <= self.hi else min(self.lo**exponent,self.hi**exponent)
        return self.enclose(lower,max(self.lo**exponent,self.hi**exponent))

    def __truediv__(self, other):
        return self*self.of(other)**(-1)

    def magnitude(self):
        return max(abs(self.lo),abs(self.hi))


def interval_evaluator(bounds):
    @cache
    def evaluate(expr):
        if expr in bounds:
            return bounds[expr]
        if expr.is_Rational:
            return Interval.point(Q(int(expr.p),int(expr.q)))
        if expr.func == sp.Add:
            return sum(evaluate(arg) for arg in expr.args)
        if expr.func == sp.Mul:
            result = Interval.point(1)
            for arg in expr.args:
                result *= evaluate(arg)
            return result
        assert expr.func == sp.Pow and expr.exp.is_Integer, expr
        return evaluate(expr.base)**int(expr.exp)

    return evaluate


def geometry(k, z):
    c, s = (1-k*k)/(1+k*k), 2*k/(1+k*k)
    cz, sz = (1-z*z)/(1+z*z), 2*z/(1+z*z)
    w = -(4*c**3-3*c)*cz+(3*s-4*s**3)*sz
    p = (2*c*c-1)*cz-2*s*c*sz
    return c, w, p, c*cz-s*sz


def energy(norms, thresholds, k, z):
    _, w, p, _ = geometry(k,z)
    result = 0
    for norm,t in zip(norms,thresholds):
        a = norm**2
        result += (1-a*(1-t)**2*(t+2)+a*a*(1-t)**3)/3
    for i,j,correlation in ((0,3,w),(0,2,p),(1,3,p)):
        g = correlation*norms[i]*norms[j]
        for target in (i,j):
            b = norms[target]**2*thresholds[target]
            result += (g-b)**3/(3*g)
    return result


def matrix_at(matrix, evaluate):
    return [[evaluate(matrix[i,j]) for j in range(matrix.cols)] for i in range(matrix.rows)]


def check_root(equations, variables, center, radius):
    center_eval = interval_evaluator(dict(zip(variables,map(Interval.point,center))))
    box = {x: Interval(c-radius,c+radius) for x,c in zip(variables,center)}
    box_eval = interval_evaluator(box)
    jacobian = sp.Matrix(equations).jacobian(variables)
    point_matrix = sp.Matrix([[(v.lo+v.hi)/2 for v in row]
                              for row in matrix_at(jacobian,center_eval)])
    inverse = point_matrix.inv().applyfunc(lambda x: sp.Rational(round(x*10**9),10**9))
    preconditioner = [[Q(int(x.p),int(x.q)) for x in row] for row in inverse.tolist()]
    residual = [center_eval(expr) for expr in equations]
    for row in preconditioner:
        assert sum(c*f for c,f in zip(row,residual)).magnitude() < radius/4
    enclosed = matrix_at(jacobian,box_eval)
    for i,row in enumerate(preconditioner):
        defects = [
            (int(i==j)-sum(row[k]*enclosed[k][j] for k in range(len(row)))).magnitude()
            for j in range(len(row))
        ]
        assert sum(defects) < Q(1,4)
    return box


def ldlt(matrix):
    n = len(matrix)
    lower = [[Interval.point(int(i==j)) for j in range(n)] for i in range(n)]
    diagonals = []
    for j in range(n):
        pivot = matrix[j][j]-sum(lower[j][k]**2*diagonals[k] for k in range(j))
        assert pivot.lo > 0
        diagonals.append(pivot)
        for i in range(j+1,n):
            remainder = matrix[i][j]-sum(lower[i][k]*lower[j][k]*diagonals[k] for k in range(j))
            lower[i][j] = remainder/pivot
    return lower, diagonals


def two_active_loss(norms, thresholds, corr, evaluate):
    total = 0
    for i, (norm, threshold) in enumerate(zip(norms,thresholds)):
        b = -norm**2*threshold
        row = [norm*norms[j]*corr[i][j] for j in range(4)]
        for j,k in combinations(range(4),2):
            den = 12*row[j]*row[k]
            squares, cross = 0, 0
            for mask in product((0,1),repeat=2):
                vertex = b+mask[0]*row[j]+mask[1]*row[k]
                bound = evaluate(vertex)
                assert bound.lo*bound.hi > 0
                if bound.lo > 0:
                    sign = (-1)**sum(mask)
                    squares += sign*vertex**4
                    if (i==j and mask[0]) or (i==k and mask[1]):
                        cross += 4*sign*vertex**3
            moment = squares/den
            total += moment
            if i in (j,k):
                total += sp.Rational(1,3)-cross/den+moment/row[i]
    return total


def check_transition():
    A,D,T,V,k,z = sp.symbols("A D T V k z")
    params = (A,D,T,V)
    reflected = energy((A,D,D,A),(T,V,V,T),k,z)
    coordinates = (*params,z)
    equations = [reflected.diff(x).subs(z,0) for x in coordinates]
    center = tuple(map(Q,("1.15765373695","1.13336561298","0.20464602359",
                          "0.15944087138","0.33492233553")))
    box = check_root(equations,(*params,k),center,Q(1,10**9))
    box[z] = Interval.point(0)
    evaluate = interval_evaluator(box)
    c,w,p,middle = geometry(k,z)
    cap = evaluate(c)
    assert Q(79828142,10**8) < cap.lo <= cap.hi < Q(79828144,10**8)
    # A fixed saturated trial point gives the loss budget used for global profiling.
    witness_box = dict(box)
    witness_box.update(zip(params,map(Interval.point,center[:4])))
    assert interval_evaluator(witness_box)(reflected).hi < Q("0.05704616")

    # Curvature in all eight length/threshold variables and the angle.
    norms = sp.symbols("a0:4")
    thresholds = sp.symbols("t0:4")
    full = energy(norms,thresholds,k,z)
    full_box = dict(box)
    full_box.update(zip(norms,(box[A],box[D],box[D],box[A])))
    full_box.update(zip(thresholds,(box[T],box[V],box[V],box[T])))
    full_eval = interval_evaluator(full_box)
    ldlt(matrix_at(sp.hessian(full,(*norms,*thresholds,z)),full_eval))

    # Check the convexity box reached by the global localization verifier.
    outer_a = (Q("1.338"), Q("1.342"))
    inner_a = (Q("1.283"), Q("1.287"))
    outer_s = Interval(Q("1.1567"), Q("1.1585"))
    inner_s = Interval(Q("1.1326"), Q("1.1345"))
    for (alo, ahi), s in ((outer_a, outer_s), (inner_a, inner_s)):
        assert s.lo**2 < alo <= ahi < s.hi**2
    z_upper = Q("0.0009")
    assert interval_evaluator({k: box[k], z: Interval.point(z_upper)})(w).lo > Q("0.3615")
    outer_t = Interval(Q("0.203"), Q("0.206"))
    inner_t = Interval(Q("0.158"), Q("0.161"))
    convex_box = {k: box[k], z: Interval(0, z_upper)}
    convex_box.update(zip(norms,(outer_s,inner_s,inner_s,outer_s)))
    convex_box.update(zip(thresholds,(outer_t,inner_t,inner_t,outer_t)))
    convex_eval = interval_evaluator(convex_box)
    for i,j,correlation in ((0,3,w),(0,2,p),(1,3,p)):
        g = correlation*norms[i]*norms[j]
        for target in (i,j):
            assert convex_eval(g-norms[target]**2*thresholds[target]).lo > 0
    ldlt(matrix_at(sp.hessian(full,(*norms,*thresholds,z)),convex_eval))

    # Schur derivative of the optimized z gradient as k varies at z=0.
    hessian = matrix_at(sp.hessian(reflected,params),evaluate)
    lower, diagonals = ldlt(hessian)

    def forward(rhs):
        result = []
        for i,b in enumerate(rhs):
            result.append(b-sum(lower[i][j]*result[j] for j in range(i)))
        return result

    vk = forward([evaluate(reflected.diff(x,k)) for x in params])
    vz = forward([evaluate(reflected.diff(x,z)) for x in params])
    derivative = evaluate(reflected.diff(z,k))-sum(x*y/d for x,y,d in zip(vk,vz,diagonals))
    assert derivative.lo > 0
    angular_curvature = evaluate(reflected.diff(z,2))-sum(
        x*x/d for x,d in zip(vz,diagonals)
    )
    assert angular_curvature.lo > 0
    cap_derivative = evaluate(c.diff(k))
    opening_slope = -2*derivative/(cap_derivative*angular_curvature)
    curvature_jump = -(derivative/cap_derivative)**2/angular_curvature
    assert Q("4.04434") < opening_slope.lo <= opening_slope.hi < Q("4.04436")
    assert Q("-56.353") < curvature_jump.lo <= curvature_jump.hi < Q("-56.352")

    # Every conditional cube vertex is separated from its row hinge.
    corr = ((1,-c,p,w),(-c,1,-middle,p),(p,-middle,1,-c),(w,p,-c,1))
    for i in range(4):
        b = norms[i]**2*thresholds[i]
        for mask in product((0,1), repeat=4):
            vertex = -b+sum(norms[i]*norms[j]*corr[i][j]*mask[j] for j in range(4))
            bound = full_eval(vertex)
            assert bound.lo*bound.hi > 0
    for i,j,correlation in ((0,3,w),(0,2,p),(1,3,p)):
        g = correlation*norms[i]*norms[j]
        for target in (i,j):
            assert full_eval(g-norms[target]**2*thresholds[target]).lo > 0

    # Derivative with respect to q: the two-active supports enter,
    # while the derivative of the singleton probability multiplies a
    # stationary gradient and therefore vanishes in the equation vector.
    pair_loss = two_active_loss((A,D,D,A),(T,V,V,T),corr,evaluate)
    vq = forward([evaluate(pair_loss.diff(x)) for x in params])
    partial_q = evaluate(pair_loss.diff(z))-sum(x*y/d for x,y,d in zip(vq,vz,diagonals))
    cap_slope = -cap_derivative*partial_q/derivative
    assert -Q(95392,10**6) < cap_slope.lo <= cap_slope.hi < -Q(95389,10**6)


if __name__ == "__main__":
    check_transition()
    print("four-line local switch: root, localization-box Hessian, cap displacement and one-sided derivatives passed")
