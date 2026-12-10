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
