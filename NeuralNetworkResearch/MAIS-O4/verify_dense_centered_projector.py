"""Check the exact dense optimum within mean-matched rank-two projectors."""

from fractions import Fraction as Q

import sympy as sp

from exact_support_loss import model_loss
from verify_four_line_cap import bernstein_lower_bound


def clipping_gain(z, i, triangle):
    target = z[i]
    u,v = (z[j] for j in range(3) if i != j)
    d = sum(t*t for t in z)
    a = 1-target**2/d
    g,h = target*u/d,target*v/d
    threshold = target*(u+v-target)/(2*d)
    if triangle:
        moment = threshold**5
    elif i == 0:
        return 0
    else:
        moment = threshold**5-(threshold-h)**5
    return (a+1)*moment/(60*a*a*g*h)


def verify_centered_projector():
    x,y,r,t = sp.symbols("x y r t")
    z = (sp.Integer(1),x,y)
    square = ((Q(0),Q(1)),(Q(0),Q(1)))
    regions = (
        (True,{x:1-r/2,y:1-r/2-(1-r)*t}),
        (False,{x:(1-r)*(1-t)+r/2,y:r/2}),
    )
    for triangle,transform in regions:
        saving = sum(clipping_gain(z,i,triangle) for i in range(3))
        numerator,denominator = sp.fraction(sp.cancel(sp.Rational(1,4608)-saving))
        assert all(value>=0 for value in sp.Poly(denominator,x,y).coeffs())
        polynomial = sp.Poly(numerator.subs(transform,simultaneous=True),r,t)
        assert bernstein_lower_bound(polynomial,(r,t),square)>=0

    gram = [[Q(i==j)-Q(1,3) for j in range(3)] for i in range(3)]
    value = model_loss(gram,[Q(1,2)]*3,Q(1))
    assert value == Q(1,12)-Q(1,4608)
    print(f"dense centered projectors: both hinge regions certified, minimum {value}")


if __name__ == "__main__":
    verify_centered_projector()
