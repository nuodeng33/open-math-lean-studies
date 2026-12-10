"""Isolate the suboptimal dense isosceles stationary branch."""

from fractions import Fraction as Q
from itertools import product

import sympy as sp

from verify_four_line_local_switch import Interval, check_root, interval_evaluator, ldlt, matrix_at


def dense_loss(r,s,t,u,v,e,f,j):
    # Columns (r,0),(-s,t),(-u,-v). The three off-diagonal
    # Gram entries are the negatives of g01,g02,g12.
    slopes = (r*r,s*s+t*t,u*u+v*v)
    g01,g02,g12 = r*s,r*u,t*v-s*u
    off = ((g01,g02),(g01,g12),(g02,g12))
    offsets = (e,f,j)
    affine = (3-2*sum(slopes)+sum(a*a for a in slopes)+2*(g01*g01+g02*g02+g12*g12))/12
    affine += sum(x*x for x in offsets)
    saving = 0
    for a,(g,h),x in zip(slopes,off,offsets):
        depth = (g+h-1+a)/2-x
        # This chamber is verified at the isolated root.
        saving += (a+1)*depth**5/(60*a*a*g*h)
    return affine-saving, slopes, off


def check_isosceles():
    r,s,t,u,v,e,f,j = sp.symbols("r s t u v e f j")
    full, slopes, off = dense_loss(r,s,t,u,v,e,f,j)
    symmetry = {u:s,v:t,j:f}
    restricted = full.subs(symmetry)
    variables = (r,s,t,e,f)
    center = tuple(map(Q,(
        "0.6600443108736028384391743441728",
        "0.5347869425514679369747358179324",
        "0.7129846425299898294125793663632",
        "-0.0000638322886772362616137112044",
        "-0.0018331621671117358496412130195",
    )))
    box = check_root([restricted.diff(x) for x in variables],variables,center,Q(1,10**12))
    full_box = dict(box) | {u:box[s],v:box[t],j:box[f]}
    evaluate = interval_evaluator(full_box)
    for a,(g,h),x in zip(slopes,off,(e,f,j)):
        depth = (g+h-1+a)/2-x
        assert evaluate(depth).lo > 0
        for cutoff in (a,g,h):
            assert evaluate(cutoff-depth).lo > 0

        bias = (1-a+g+h)/2+x
        for i,k,l in product((0,1),repeat=3):
            value = evaluate(bias+i*a-k*g-l*h)
            assert value.lo*value.hi > 0

    ldlt(matrix_at(sp.hessian(full,(r,s,t,u,v,e,f,j)),evaluate))
    bound = evaluate(full)
    # The equilateral gain bounds from verify_dense_first_cap.py.
    equilateral = Interval(1-3*Q("0.305636802394"),1-3*Q("0.305636802386"))
    gap = bound-equilateral
    assert Q("0.000003") < gap.lo <= gap.hi < Q("0.00000301")
    assert evaluate(s*s-Q("0.60003")**2*(s*s+t*t)).lo > 0
    assert evaluate(Q("0.60004")**2*(s*s+t*t)-s*s).lo > 0
    assert evaluate(Q("0.60003")*(s*s+t*t)-(t*t-s*s)).lo > 0
    print("dense isosceles: exact root, full Hessian, cube signs, coherence and loss gap passed")


if __name__ == "__main__":
    check_isosceles()
