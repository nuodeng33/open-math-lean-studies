"""Reciprocal row certificate at three activation probabilities."""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import json
from math import comb, isqrt
from pathlib import Path
import subprocess

import sympy as sp

from verify_four_line_local_switch import Interval, interval_evaluator, matrix_at, ldlt


@dataclass(frozen=True)
class Fixture:
    beta: tuple
    lengths: tuple
    ratios: tuple
    local_box: tuple

    def __post_init__(self):
        for name in ("beta", "lengths", "ratios"):
            object.__setattr__(self, name, tuple(map(Q, getattr(self, name))))
        object.__setattr__(self, "local_box", tuple(tuple(map(Q, span)) for span in self.local_box))


FIXTURES = {
    Q(1, 4): Fixture(
        ("0.0183763729854392426962226", "0.0183763729854392426962228"),
        (".4", "3.3"), (".17", "1.45"),
        ((".47", ".505"), (".47", ".505"), (".012", ".027")),
    ),
    Q(1, 2): Fixture(
        ("0.16630493219099574399", "0.16630493219099574419"),
        (".13", "5.4"), (".075", "3.25"),
        ((".45", ".55"), (".45", ".55"), (".12", ".21")),
    ),
    Q(3, 4): Fixture(
        ("0.4755046176324755397175230", "0.4755046176324755397175233"),
        (".026", "4.7"), (".037", "6.75"),
        ((".489", ".512"), (".489", ".512"), (".466", ".488")),
    ),
}

U, V, B = sp.symbols("u v b")
ROW_COORDS = (U, V, B)


def row_moments(q):
    q = sp.Rational(q)
    sparsity = 1-q

    def raw_moment(order):
        moments = [sp.Integer(1)]+[q/sp.Integer(i+1) for i in range(1,order+1)]
        return sum(
            comb(order,j)*comb(j,k)*B**(order-j)*(-U)**k*(-V)**(j-k)*moments[k]*moments[j-k]
            for j in range(order+1) for k in range(j+1)
        )

    def positive_moment(order):
        return (
            sparsity**2*B**order
            + sparsity*q*B**(order+1)*(1/U+1/V)/(order+1)
            + q**2*B**(order+2)/((order+1)*(order+2)*U*V)
        )

    negative_third = raw_moment(3)-positive_moment(3)
    square = sparsity*positive_moment(2)+q*(
        sp.Rational(1,3)+raw_moment(1)+raw_moment(2)+negative_third/3
    )
    cross = q*(sp.Rational(1,3)+raw_moment(1)/2-negative_third/6)
    return square, cross


def check_profile(q, fixture, square, cross):
    # The local box stays in the conditional chamber of row_moments.
    (ul, uh), (vl, vh), (bl, bh) = fixture.local_box
    assert ul < Q(1,2) < uh and vl < Q(1,2) < vh
    assert 0 < bl < fixture.beta[0] < fixture.beta[1] < bh < min(ul,vl)
    assert 1-uh-vh+bl > 0

    symmetric = {U:sp.Rational(1,2),V:sp.Rational(1,2)}
    gain = cross**2/square
    equilateral_gain = gain.subs(symmetric)
    gain_derivative = equilateral_gain.diff(B)
    blo,bhi = fixture.beta
    assert gain_derivative.subs(B,blo)>0>gain_derivative.subs(B,bhi)
    beta = Interval(blo,bhi)
    evaluate = interval_evaluator({B:beta})
    tangent = evaluate((gain.diff(U)/2).subs(symmetric))
    target = evaluate(equilateral_gain)
    assert tangent.hi < 0
    scale = evaluate((cross/square).subs(symmetric))

    equilateral_loss_upper = q-3*target.lo
    length_lo,length_hi = fixture.lengths
    ratio_lo,ratio_hi = fixture.ratios
    v = q/3-q*q/4
    assert equilateral_loss_upper < min(
        (1-length_lo)**2*v, q/3*((length_hi-1)/(length_hi+1))**2,
    )
    assert ratio_lo**2 < length_lo/(4*length_hi)
    assert ratio_hi**2 > length_hi/(4*length_lo)
    return target,tangent,scale,beta


def check_local_curvature(fixture, square, cross, target, tangent):
    gain_level, slope = sp.symbols("A K")

    def potential(z):
        return (4*z*z-1)/(4*z*z+1)

    gap = (gain_level+slope*(potential(U)+potential(V)))*square-cross**2
    hessian = sp.hessian(gap,ROW_COORDS)
    pending = [fixture.local_box]
    checked = 0
    while pending:
        box = pending.pop()
        checked += 1
        assert checked < 200_000
        bounds = {gain_level:target,slope:tangent}|dict(zip(ROW_COORDS,map(lambda x:Interval(*x),box)))
        try:
            ldlt(matrix_at(hessian,interval_evaluator(bounds)))
        except AssertionError:
            d = max(range(3),key=lambda i:box[i][1]-box[i][0])
            lo,hi = box[d]
            assert hi-lo > Q(1,10**7)
            midpoint = (lo+hi)/2
            left,right = list(box),list(box)
            left[d],right[d] = (lo,midpoint),(midpoint,hi)
            pending.extend((left,right))
    print(f"local Hessian: {checked} boxes",flush=True)


def sqrt_bound(value):
    denominator = 10**20
    return Interval(
        Q(isqrt(int(value.lo*denominator**2)),denominator),
        Q(isqrt(int(value.hi*denominator**2))+1,denominator),
    )


def check_angle_curvature(q, square, cross, scale, beta):
    a = sp.symbols("a")
    risk = sp.Rational(q)/3-2*a*cross+a*a*square
    row_variables = (a,U,V,B)
    row_bounds = {
        a:scale,U:Interval.point(Q(1,2)),V:Interval.point(Q(1,2)),B:beta,
    }
    eval_row = interval_evaluator(row_bounds)
    row_gradient = [eval_row(risk.diff(z)) for z in row_variables]
    row_hessian = matrix_at(sp.hessian(risk,row_variables),eval_row)

    norms = sp.symbols("s0:3")
    offsets = sp.symbols("b0:3")
    k,ell = sp.symbols("k ell")
    coordinates = (*norms,*offsets,k,ell)
    norm = sqrt_bound(scale)
    root3 = sqrt_bound(Interval.point(Q(3)))
    eval_shape = interval_evaluator(
        dict.fromkeys(norms,norm)|dict.fromkeys(offsets,beta)|{k:root3,ell:root3}
    )

    def cos(z):
        return (1-z*z)/(1+z*z)

    def sin(z):
        return 2*z/(1+z*z)

    outer = cos(k)*cos(ell)-sin(k)*sin(ell)
    corr = ((1,cos(k),outer),(cos(k),1,cos(ell)),(outer,cos(ell),1))
    hessian = [[Interval.point(Q(0)) for _ in coordinates] for _ in coordinates]
    for i,norm_i in enumerate(norms):
        params = (norm_i**2,*(-corr[i][j]*norm_j/norm_i for j,norm_j in enumerate(norms) if j!=i),offsets[i])
        jacobian = matrix_at(sp.Matrix(params).jacobian(coordinates),eval_shape)
        derivatives = [matrix_at(sp.hessian(g,coordinates),eval_shape) for g in params]
        for p in range(len(coordinates)):
            for t in range(len(coordinates)):
                hessian[p][t] += sum(
                    jacobian[x][p]*row_hessian[x][y]*jacobian[y][t]
                    for x in range(4) for y in range(4)
                )
                hessian[p][t] += sum(row_gradient[x]*derivatives[x][p][t] for x in range(4))
    ldlt(hessian)
    print("full angular Hessian passed",flush=True)


def interval_endpoints(bounds):
    return [float(bounds.lo),float(bounds.hi)]


def verify(q):
    print(f"reciprocal row certificate at q={q}",flush=True)
    fixture = FIXTURES[q]
    square,cross = row_moments(q)
    target,tangent,scale,beta = check_profile(q,fixture,square,cross)
    check_local_curvature(fixture,square,cross,target,tangent)
    check_angle_curvature(q,square,cross,scale,beta)

    # Node pads these rounded binary64 endpoints outwards, and pads the
    # local skip-box endpoints inwards before relying on the local proof.
    fixture_data = {
        "q":float(q),"target":interval_endpoints(target),"tangent":interval_endpoints(tangent),
        "ratios":list(map(float,fixture.ratios)),
        "localBox":[list(map(float,span)) for span in fixture.local_box],
    }
    script = str(Path(__file__).with_name("verify_middle_first_cap.cjs"))
    subprocess.run(["node",script,json.dumps(fixture_data)],check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--activation",choices=tuple(map(str,FIXTURES)))
    args = parser.parse_args()
    for q in (Q(args.activation),) if args.activation else FIXTURES:
        verify(q)


if __name__ == "__main__":
    main()
