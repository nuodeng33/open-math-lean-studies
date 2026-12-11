"""Exact partitioned projector bound for the weighted O4 row certificate."""

from fractions import Fraction

from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from verify_weighted_integrated_local import _bernstein_positive


MAX_PERFECT_BONUS = Fraction(5,2)
NEAR_PROJECTOR_FACTOR = Fraction(1,3)
FAR_PROJECTOR_FACTOR = Fraction(8,25)
NEAR_ERROR = Fraction(259,50)
FAR_ERROR = Fraction(167,30)


def partitioned_weighted_multiplier(kappa):
    assert kappa>NEAR_PROJECTOR_FACTOR
    return kappa*max(NEAR_ERROR/(kappa-NEAR_PROJECTOR_FACTOR),
                     FAR_ERROR/(kappa-FAR_PROJECTOR_FACTOR))


def _projector_margin(x,y,z,gamma):
    h=x*x+y*y+z*z
    spread=(x-y)**2+(y-z)**2+(z-x)**2
    imbalance=sum((p*(h-p*p)*d)**2 for p,d in ((x,y-z),(y,z-x),(z,x-y)))
    # After ordering x<=y<=z, the largest coordinate has no positive
    # bonus and (h-3*y^2)_+ <= z^2-y^2 for the middle coordinate.
    bonus=(h-3*x*x)**8+(z*z-y*y)**8
    return 4*gamma*h**7*spread-9*h**4*imbalance-QQ(4,81)*QQ.convert(MAX_PERFECT_BONUS)*bonus


def verify_partitioned_weighted_projector():
    # Split sorted coordinates by a >= 3(b+c)/2. The near coordinates
    # use the substitution a <- a+3(b+c)/2. In the far box set b+c=1.
    _,a,b,c=ring("a,b,c",QQ)
    x=a+QQ(3,2)*(b+c)
    near=_projector_margin(x,x+b,x+b+c,QQ.convert(NEAR_PROJECTOR_FACTOR))
    assert min(near.values())>0

    _,u,v=ring("u,v",QQ)
    x=QQ(3,2)*u
    far=_projector_margin(x,x+v,x+1,QQ.convert(FAR_PROJECTOR_FACTOR))
    assert _bernstein_positive(far,u,v)

    # Below s=50/59 the near error matrix is dominated by
    # diag(39/20,16/25). Check its decreasing determinant at the endpoint.
    smax=QQ(50,59)
    assert QQ(39,20)-QQ(9,8)*(smax**2+smax)>0
    assert -QQ(345,1000)+QQ(6,100)*smax<0
    assert QQ(273,1000)-QQ(345,1000)*smax+QQ(3,100)*smax**2>0

    # The far error matrix uses diag(9/4,5*gamma/3).
    _,s=ring("s",QQ)
    gamma=QQ.convert(FAR_PROJECTOR_FACTOR)
    determinant=(QQ(9,4)-QQ(9,8)*(s*s+s))*gamma/6-9*gamma*s*(1-s)/16
    assert determinant==3*gamma*(1-s)**2/8
