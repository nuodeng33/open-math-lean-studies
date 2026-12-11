"""Exact replay of a doubly coupled O6 fit with rank-three input blocks."""

import sympy as sp

from verify_single_frequency_rank_counterexample import (
    add,
    exact_jacobian,
    frequency,
    grid_product,
    scale,
    unit_grid,
)


def rank(matrix):
    return sp.Matrix(matrix).applyfunc(sp.expand).to_DM().convert_to(sp.QQ_I).rank()


def verify_axis_reductions():
    left, right = sp.eye(2).columnspace()
    native_a, shared_other, scalar_a, scalar_b = sp.eye(4).columnspace()
    a_sides = ((native_a,left),(shared_other,right),(scalar_a,left),(scalar_a,right))
    for opposite_side, expected_rank in ((left,14),(right,15)):
        b_sides = ((native_a,left),(native_a+shared_other,opposite_side),
                   (scalar_b,left),(scalar_b,right))
        columns = [sp.kronecker_product(v,a,b) for v,a in a_sides for b in (left,right)]
        columns += [sp.kronecker_product(v,a,b) for v,b in b_sides for a in (left,right)]
        assert rank(sp.Matrix.hstack(*columns)) == expected_rank

    # In the shared case the exact shape curve is transverse to alpha=1.
    beta,gamma,y,z = sp.symbols("beta gamma y z", real=True)
    collinear = ((1+beta)*(1-gamma)*sp.sin(y)*sp.cos(z)
                 -(1-beta)*(1+gamma)*sp.cos(y)*sp.sin(z))
    orthogonal = ((1-beta)*(1-gamma)*sp.cos(y)*sp.cos(z)
                  +(1+beta)*(1+gamma)*sp.sin(y)*sp.sin(z))
    for sign in (-1,1):
        dc = (sp.diff(collinear,beta)+sp.diff(collinear,gamma)).subs({beta:sign,gamma:sign})
        do = (sp.diff(orthogonal,beta)-sp.diff(orthogonal,gamma)).subs({beta:sign,gamma:-sign})
        assert sp.trigsimp(dc**2-4*sp.sin(y-z)**2) == 0
        assert sp.trigsimp(do**2-4*sp.cos(y-z)**2) == 0

    # Shared readout lines do not force the active auxiliary axis to be principal.
    axis_p = (1+sp.I*sp.sqrt(3))/2
    axis_q = (-1+sp.I*sp.sqrt(3))/2
    ratio = sp.simplify((axis_p-1)/(axis_q-1))
    assert sp.simplify(ratio-(sp.Rational(1,2)-sp.I*sp.sqrt(3)/6)) == 0
    print("Exact axis checks: off-diagonal ranks 28/30 and both shared shape derivatives")


def parameters():
    c1,s1 = frequency(1)
    c2,s2 = frequency(2)
    q = sp.Rational
    x1 = add(c1,s1)
    x2 = add(scale(c2,-1),s2)
    return [
        (c1,c1,0,scale(add(c1,scale(s1,-1)),q(1,5)),1),
        (s1,scale(s1,-1),0,scale(add(c1,s1),q(1,5)),1),
        (x1,x1,q(1,2),scale(add(s1,s2),q(1,10)),2),
        (x1,x1,-q(1,2),scale(add(s1,scale(s2,-1)),q(1,10)),2),
        (s2,s2,0,scale(add(scale(c2,-1),s2),q(1,5)),1),
        (scale(c2,-1),c2,0,scale(add(c2,s2),-q(1,5)),1),
        (x2,x2,q(1,2),scale(add(s2,s1),-q(1,10)),2),
        (x2,x2,-q(1,2),scale(add(scale(s2,-1),s1),q(1,10)),2),
    ]


def verify():
    params = parameters()
    units = [(unit_grid(a,b,d),v) for a,b,d,v,_ in params]
    dc = [sp.Rational(1,5),0,0,0,0]
    for u,v in units:
        dc = add(dc,scale(v,-sp.expand(grid_product(u,u)[0])))
    units.append((unit_grid([0]*5,[0]*5,1),dc))

    for orbit,offset in ((1,0),(2,4)):
        block = units[offset:offset+4]
        coordinates = (
            5*orbit,5*(5-orbit),orbit,5-orbit,
        )
        shapes = [[u[i] for i in coordinates] for u,_ in block]
        product_coords = [
            5*i+j for i in (orbit,5-orbit) for j in (orbit,5-orbit)
        ]
        products = [[grid_product(u,u)[i] for i in product_coords] for u,_ in block]
        assert rank(shapes) == 3
        assert rank(products) == 3
        assert rank([v for _,v in block]) == 3

    assert rank(exact_jacobian(units)) == 105

    # Normalize the duplicate harmonic coefficients by sqrt(2), scaling the
    # corresponding output columns by two. Split each DC sum equally
    # between the left and the right lookup table.
    input_sq = sp.Rational(5,2)
    output_sq = 5*sum(sp.expand(x*sp.conjugate(x)) for x in dc)
    for a,b,d,v,gauge_sq in params:
        input_sq += sp.Rational(5,gauge_sq)*sum(
            sp.expand(x*sp.conjugate(x)) for x in a+b
        )+sp.Rational(5,2*gauge_sq)*d*d
        output_sq += 5*gauge_sq*gauge_sq*sum(
            sp.expand(x*sp.conjugate(x)) for x in v
        )
    assert input_sq == sp.Rational(175,4)
    assert output_sq == sp.Rational(289,80)
    assert input_sq+output_sq == sp.Rational(3789,80)
    canonical_sq = sp.Rational(451,10)
    assert canonical_sq > 36
    assert input_sq+output_sq < canonical_sq+13
    print("doubly coupled exact fit: input, mixed, and output ranks 3 in both orbits")
    print("exact Jacobian rank 105 and gauge-normalized norm squared 3789/80")


if __name__=="__main__":
    verify()
    verify_axis_reductions()
