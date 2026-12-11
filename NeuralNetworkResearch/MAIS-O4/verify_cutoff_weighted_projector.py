"""Exact projector certificate for the compact positive row correction."""

from fractions import Fraction
from math import comb

from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from verify_partitioned_weighted_projector import (
    FAR_PROJECTOR_FACTOR, verify_partitioned_weighted_projector,
)


CUTOFF_SCALE = Fraction(400)
CUTOFF_BONUS = Fraction(3)


def _bernstein_table(poly,u,v):
    n,m=poly.degree(u),poly.degree(v)
    along_u=[[sum(poly.get((k,j),QQ.zero)*QQ(comb(i,k),comb(n,k)) for k in range(i+1))
              for j in range(m+1)] for i in range(n+1)]
    return [[sum(along_u[i][k]*QQ(comb(j,k),comb(m,k)) for k in range(j+1))
             for j in range(m+1)] for i in range(n+1)]


def _halve(points):
    left,right=[points[0]],[points[-1]]
    while len(points)>1:
        points=[(a+b)/2 for a,b in zip(points,points[1:])]
        left.append(points[0])
        right.append(points[-1])
    return left,right[::-1]


def _split(table,axis):
    if axis==0:
        columns=zip(*table)
        parts=zip(*(_halve(list(column)) for column in columns))
        return tuple([list(row) for row in zip(*part)] for part in parts)
    return tuple([list(row) for row in part] for part in zip(*(_halve(row) for row in table)))


def verify_cutoff_weighted_projector():
    """Prove the same projector constants for the compact bonus."""
    verify_partitioned_weighted_projector()
    scale=QQ.convert(CUTOFF_SCALE)
    cutoff=QQ(2,25)
    # Order the unnormalized coordinates a, a+b, a+b+c. If the
    # smallest coordinate divided by the spread b+c is at least 2/25,
    # then 400*a^2 >= a^2+2*(a+b+c)^2 >= h, so every bonus vanishes.
    assert (scale-3)*cutoff**2-4*cutoff-2>0
    assert 2*(scale-3)*cutoff-4>0

    _,u,v=ring("u,v",QQ)
    x=cutoff*u
    y,z=x+v,x+1
    h=x*x+y*y+z*z
    spread=(x-y)**2+(y-z)**2+(z-x)**2
    imbalance=sum((p*(h-p*p)*d)**2 for p,d in ((x,y-z),(y,z-x),(z,x-y)))
    x_term,y_term=h-scale*x*x,h-scale*y*y
    margin=4*QQ.convert(FAR_PROJECTOR_FACTOR)*h**3*spread-9*imbalance
    penalty=QQ(4,81)*QQ.convert(CUTOFF_BONUS)*h**2
    one=margin-penalty*x_term**2
    both=one-penalty*y_term**2

    pending=[(tuple(_bernstein_table(p,u,v) for p in (x_term,y_term,one,both)),0)]
    accepted=0
    while pending:
        tables,depth=pending.pop()
        x_bound,y_bound,one_bound,both_bound=tables
        # The largest coordinate never contributes. When a sign is not
        # resolved, the corresponding ordinary square bounds the positive-part square.
        if (max(map(max,x_bound))<=0
                or (max(map(max,y_bound))<=0 and min(map(min,one_bound))>=0)
                or min(map(min,both_bound))>=0):
            accepted+=1
            continue
        assert depth<12, "cutoff projector rectangle unresolved"
        pending.extend((part,depth+1) for part in zip(*(_split(t,depth%2) for t in tables)))
    return accepted
