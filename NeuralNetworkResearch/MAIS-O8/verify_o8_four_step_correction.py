"""Finite identities and perturbed recurrences for the four-step correction."""
from fractions import Fraction as F
from itertools import product
import sympy as sp


def identities():
    a = sp.symbols("a:4")
    first = [y-x for x, y in zip(a, a[1:])]
    second = [y-x for x, y in zip(first, first[1:])]
    assert sp.expand(sum(second)-a[0]+a[1]+a[2]-a[3]) == 0

    # Constant, linear and nonlinear parts of the logistic term.
    f, f0, z, z0, y, y0, slope = sp.symbols("f f0 z z0 y y0 slope")
    total = z*y-z*y0-z0*slope*f0
    residual = (z-z0)*(y-y0)+z0*(slope*(f-f0)+y-y0-slope*f)
    assert sp.expand(total-residual) == 0

    # Inspect the coefficient of the pair-start decrement ratio at step 0.
    t, L, g, a, b, c, u, v = sp.symbols("t L g a b c u v")
    D = L*t+t**2*(a*g)+u*t**3
    D2 = L*t+t**2*((a+t*b)*g)+v*t**3
    ratio = (1-D)*(1-L*t+c*t*t)*D2/D
    assert sp.simplify(sp.cancel(ratio).subs(t, 0)-1) == 0
    assert sp.simplify(sp.cancel(sp.diff(ratio, t)).subs(t, 0)+2*L) == 0


def pair_ratios():
    count = 0
    g2 = F(5, 2)
    L = 30
    for j, m, signs in product((12, 17, 24), range(1, 64),
                               product((-1, 1), repeat=3)):
        t = F(1, 2**j)
        y = F(m, 64)
        outputs = []
        for z in signs:
            r = 1-t*L+t*t*g2*(F(1, 2)-abs(y))+z*t**3
            outputs.append(r)
            y = (y-(1 if y > 0 else -1))/r
        a, b, c = outputs
        ratio = a*b*(1-c)/(1-a)
        assert abs(ratio-1+2*L*t) <= 2*L**2*t**2
        count += 1
    return count


def cancellation():
    # Arbitrary second differences, with either one leading pair or none.
    count = 0
    for lead in (0, 2):
        for orientations in product((-1, 1), repeat=6):
            signs = [1, -1][:lead]+[s*x for s in orientations for x in (1, -1, -1, 1)]
            values = [F(11, 3), F(9, 4)]
            for i in range(len(signs)-2):
                values.append(2*values[-1]-values[-2]+F((i*i)%17-8, i+3))
            sums = sum(s*x for s, x in zip(signs, values, strict=True))
            leading = (values[0]-values[1]) if lead else 0
            grouped = leading
            for j, s in enumerate(orientations):
                k = lead+4*j
                grouped += s*sum(values[i+2]-2*values[i+1]+values[i] for i in (k, k+1))
            assert sums == grouped
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    identities()
    print("perturbed ratios", pair_ratios())
    print("aligned or offset signed sums", cancellation())
