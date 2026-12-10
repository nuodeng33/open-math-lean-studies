"""Certify the reciprocal-ratio support and full local curvature at all sparsities."""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import comb, inf, isfinite, nextafter

import sympy as sp

from verify_equilateral_profile import chamber_moments


@dataclass(frozen=True)
class Interval:
    """Binary64 endpoints with outward rounding after each operation."""

    lo: float
    hi: float

    @classmethod
    def point(cls, q):
        f=float(q)
        if f == q:
            return cls(f,f)
        lo, hi = nextafter(f,-inf), nextafter(f,inf)
        assert Q(lo) <= q <= Q(hi)
        return cls(lo,hi)

    @classmethod
    def of(cls, value):
        return value if isinstance(value,cls) else cls.point(value)

    @classmethod
    def outward(cls, lo,hi):
        assert isfinite(lo) and isfinite(hi)
        return cls(nextafter(lo,-inf),nextafter(hi,inf))

    def __add__(self,other):
        other=self.of(other)
        return self.outward(self.lo+other.lo,self.hi+other.hi)

    __radd__=__add__

    def __neg__(self):
        return Interval(-self.hi,-self.lo)

    def __sub__(self,other):
        return self+-self.of(other)

    def __rsub__(self,other):
        return self.of(other)+-self

    def __mul__(self,other):
        other=self.of(other)
        x=self.lo*other.lo; y=self.lo*other.hi
        z=self.hi*other.lo; w=self.hi*other.hi
        return self.outward(min(x,y,z,w),max(x,y,z,w))

    __rmul__=__mul__

    def __truediv__(self, other):
        other = self.of(other)
        assert other.lo*other.hi > 0
        corners = (
            self.lo/other.lo, self.lo/other.hi,
            self.hi/other.lo, self.hi/other.hi,
        )
        return self.outward(min(corners),max(corners))

    def __pow__(self,exponent):
        assert exponent>=0
        value=Interval.point(1)
        for _ in range(exponent):
            value=value*self
        return value


def tangent_polynomials(b, q, u, v, midpoint):
    center = dict.fromkeys((u,v),sp.Rational(1,2))
    H, C = chamber_moments(b,q,midpoint,off=(-u,-v),anchor=center)
    axes = (u,v,b)
    at_center = lambda f: sp.expand(f.subs(center))
    Hu = [at_center(H.diff(x)) for x in axes]
    Cu = [at_center(C.diff(x)) for x in axes]
    Huu = [[at_center(H.diff(x,y)) for y in axes] for x in axes]
    Cuu = [[at_center(C.diff(x,y)) for y in axes] for x in axes]
    H, C = at_center(H), at_center(C)

    def second(i,j):
        # Numerator of the second derivative of C^2/H over H^3.
        return (
            2*H*H*(Cu[i]*Cu[j]+C*Cuu[i][j])
            -2*C*H*(Cu[i]*Hu[j]+Cu[j]*Hu[i])
            -C*C*H*Huu[i][j]+2*C*C*Hu[i]*Hu[j]
        )

    first_u = 2*C*Cu[0]*H-C*C*Hu[0]
    # p'(.5)=2, p''(.5)=-4 for p=(4u^2-1)/(4u^2+1).
    diagonal = -2*H*first_u-second(0,0)
    cross = -second(0,1)
    bias_sign = 2*Cu[2]*H-C*Hu[2]

    # In the standard representation of the permutation group, use
    # (1,-1,0) simultaneously for log norms, biases and opposite gaps.
    # Gaps are scaled by 1/sqrt(3) so their derivatives are rational.
    X, B, D = sp.symbols("X B D")
    log_norm, bias, gap = (X,-X,0), (B,-B,0), (D,-D,0)
    Hu, Cu = sp.Matrix(Hu), sp.Matrix(Cu)
    first_loss = -2*C*H*Cu+C*C*Hu
    second_loss = -2*C*H*sp.Matrix(Cuu)+C*C*sp.Matrix(Huu)
    direction = 0
    for i in range(3):
        others = [j for j in range(3) if j != i]
        dx = [log_norm[j]-log_norm[i] for j in others]
        dg = [gap[3-i-j] for j in others]
        velocity = sp.Matrix([(x+d)/2 for x,d in zip(dx,dg)]+[bias[i]])
        acceleration = sp.Matrix([
            x*x/2+x*d-d*d/6 for x,d in zip(dx,dg)
        ]+[0])
        direction += 8*C*C*H*log_norm[i]**2
        direction += 8*C*log_norm[i]*(-H*Cu+C*Hu).dot(velocity)
        direction += first_loss.dot(acceleration)+velocity.dot(second_loss*velocity)
    def entries(expr):
        matrix = sp.hessian(sp.expand(expr),(B,X,D))/2
        return [matrix[i,j] for i,j in ((0,0),(1,1),(2,2),(0,1),(0,2),(1,2))]

    base = [bias_sign, diagonal-cross, diagonal+cross, -second(0,2), -second(2,2)]
    # Near the dense endpoint use the tangent direction of an affine
    # projector as the third basis vector. This exact congruence avoids
    # subtracting large affine curvatures during interval evaluation.
    rotated = direction.subs({B:B-D,X:X+D/3},simultaneous=True)
    return base+entries(direction),base+entries(rotated)


def scaled_coefficients(expression, q, b, reverse_q):
    # Substitute b=q^2(z+1/2), remove a power of q, and optionally
    # re-express the result in 1-q. Use binomial shifts on exact coefficients.
    source = sp.Poly(expression,q,b).terms()
    power = min(i+2*j for (i,j),_ in source)
    terms = {}
    for (i,j),coefficient in source:
        degree = i+2*j-power
        qc = ((k,(-1)**k*comb(degree,k)) for k in range(degree+1)) if reverse_q else ((degree,1),)
        for k,factor in qc:
            for l in range(j+1):
                key = (k,l)
                value = Q(coefficient)*factor*comb(j,l)*Q(1,2**(j-l))
                terms[key] = terms.get(key,0)+value
    return terms,power


def coefficient_rows(terms):
    if not terms:
        return ((Interval.point(0),),)
    degree_x = max(i for i,_ in terms)
    degree_z = max(j for _,j in terms)
    return tuple(
        tuple(Interval.point(terms.get((i,j),0)) for j in range(degree_z,-1,-1))
        for i in range(degree_x,-1,-1)
    )


def with_partials(terms):
    dx = {(i-1,j):i*c for (i,j),c in terms.items() if i}
    dz = {(i,j-1):j*c for (i,j),c in terms.items() if j}
    return tuple(coefficient_rows(poly) for poly in (terms,dx,dz))


def verify_tangent(range_lo=Q(0), range_hi=Q(1)):
    assert 0 <= range_lo < range_hi <= 1
    b,q,u,v = sp.symbols("b q u v")
    branches = []
    for beta in (sp.Rational(1,4),sp.Rational(3,4)):
        lo,hi = tangent_polynomials(b,q,u,v,beta)
        side_data = []
        for reverse_q, expressions in enumerate((lo,hi)):
            scaled = [scaled_coefficients(f,q,b,reverse_q) for f in expressions]
            powers = [power for _,power in scaled]
            polynomials = [with_partials(terms) for terms,_ in scaled]
            side_data.append((powers,polynomials))
        branches.append(side_data)

    def horner(coeffs, x):
        result = Interval.point(0)
        for c in coeffs:
            result = result*x+c
        return result

    def direct(rows, x, z):
        return horner([horner(row,z-Q(1,2)) for row in rows],x)

    def evaluate(coefficients, x, z):
        x0 = Interval.point((x.lo+x.hi)/2)
        z0 = Interval.point((z.lo+z.hi)/2)
        value, dx, dz = coefficients
        return (
            direct(value,x0,z0)+direct(dx,x,z0)*(x-x0)
            +direct(dz,x,z)*(z-z0)
        )

    def chambers(qi, zi):
        beta = qi**2*zi
        return (0,) if beta.hi < Q(1,2) else (1,) if beta.lo > Q(1,2) else (0,1)

    def sign_certificate(qi, zi, sign):
        x = 1-qi if qi.lo >= Q(1,2) else qi
        side = int(qi.lo >= 0.5)
        return all((sign*evaluate(branches[i][side][1][0],x,zi)).lo > 0
                   for i in chambers(qi,zi))

    @cache
    def root_guess(q0):
        lo,hi = 0.0,1.0
        side = int(q0 >= 0.5)
        x = 1-q0 if side else q0
        for _ in range(28):
            z0 = lo+(hi-lo)/2
            branch = int(q0*q0*z0 > 0.5)
            rows = branches[branch][side][1][0][0]
            estimate = 0.0
            for row in rows:
                coefficient = 0.0
                for interval in row:
                    mid = (interval.lo+interval.hi)*0.5
                    coefficient = coefficient*(z0-0.5)+mid
                estimate = estimate*x+coefficient
            if estimate > 0:
                lo=z0
            else:
                hi=z0
        return Q((lo+hi)/2).limit_denominator(10**8)

    def curvature(qi, zi):
        hi_branch = qi.lo >= Q(1,2)
        side = int(hi_branch)
        x = 1-qi if hi_branch else qi
        q0 = Interval.point((qi.lo+qi.hi)/2)
        x0 = Interval.point(1-q0.lo) if hi_branch else q0
        active = chambers(qi,zi)
        for k in active:
            powers,polynomials = branches[k][side]
            along = None
            if len(active) == 1:
                _, kx, kz = polynomials[0]
                derivative = direct(kz,x,zi)
                center = root_guess(q0.lo)
                radius = Q(1,10**8)
                lower,upper = Interval.point(center-radius),Interval.point(center+radius)
                if (derivative.hi < 0
                    and sign_certificate(q0,lower,1) and sign_certificate(q0,upper,-1)):
                    z0 = Interval(lower.lo,upper.hi)
                    along = -direct(kx,x,zi)/derivative

            def enclosing(row):
                if along is None:
                    return evaluate(row,x,zi)
                value,dx,dz = row
                slope = direct(dx,x,zi)+direct(dz,x,zi)*along
                return direct(value,x0,z0)+slope*(x-x0)

            J,A,B,E,*standard = map(enclosing,polynomials[1:])
            _,_,pa,pb,pe,*orders = powers
            scale = 2*pb-pa-pe
            assert scale >= 0
            if min(J.lo,A.lo,E.lo) <= 0 or (A*E-2*qi**scale*B**2).lo <= 0:
                return False

            # Recover principal-minor signs after dividing out powers of q
            # so the certificate also covers the limiting interval at zero.
            a,b,c,d,e,f = standard
            oa,ob,oc,od,oe,of = orders
            first_two = [(a*b,oa+ob),(-d**2,2*od)]
            determinant = [
                (a*b*c,oa+ob+oc), (2*d*e*f,od+oe+of),
                (-a*f**2,oa+2*of), (-b*e**2,ob+2*oe), (-c*d**2,oc+2*od),
            ]
            for terms in (first_two,determinant):
                lowest = min(power for _,power in terms)
                if sum(value*qi**(power-lowest) for value,power in terms).lo <= 0:
                    return False
            if a.lo <= 0:
                return False
        return True

    cuts = [range_lo]
    if range_lo < Q(1,2) < range_hi:
        cuts.append(Q(1,2))
    cuts.append(range_hi)
    pending = list(zip(cuts,cuts[1:]))
    verified = 0
    while pending:
        lo,hi = pending.pop()
        assert hi-lo > Q(1,2**26), (lo,hi,"failed to enclose the tangent Hessian")
        samples = [root_guess(float(x)) for x in (lo,(lo+hi)/2,hi)]
        radius = max(Q(1,10**8), (hi-lo)/16)
        bounds = Interval(Interval.point(min(samples)-radius).lo,
                          Interval.point(max(samples)+radius).hi)
        qi = Interval(Interval.point(lo).lo,Interval.point(hi).hi)
        lower,upper = Interval.point(bounds.lo),Interval.point(bounds.hi)
        if (
            bounds.lo > 0 and (qi**2*upper).hi < 1
            and sign_certificate(qi,lower,1) and sign_certificate(qi,upper,-1)
            and curvature(qi,bounds)
        ):
            verified += 1
            continue
        mid = (lo+hi)/2
        pending.extend(((lo,mid),(mid,hi)))
    print(f"local equilateral tangent and angular Hessian: {verified} sparsity intervals checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--activation-range", nargs=2, type=Q, default=(Q(0),Q(1)))
    verify_tangent(*parser.parse_args().activation_range)
