"""High-precision checks of the static family and its simultaneous step.

Requires mpmath. The two analytic existence arguments are in ONE-STEP-BALANCE.md.
"""
import mpmath as mp
from itertools import product


def dot(x, y):
    return mp.fsum(a*b for a, b in zip(x, y, strict=True))


def check(L, denominator, r, step):
    w = 1/(mp.mpf(denominator)*L**2)
    top = w + (1-1/mp.mpf(denominator))/L
    eta = mp.mpf(step)
    C = 10*L
    M = mp.root(r, 3)
    e = mp.exp(-r)
    nu = e*e
    a = [M, -M*nu]

    def f(x):
        return 1/(1+mp.exp(x))

    def equations(b0, s0):
        b, s = b0*e, s0*r*e
        low = [h*r+b for h in range(1, L)] + [r-b]
        high = [h*r+2*b+s for h in range(2, L+2)]
        other = [-s/2, 2*r+s/2, 3*r+s/2]
        left = (mp.fsum(f(v) for v in low[:-1])-f(low[-1])
                + top/w*(2*C*r-s/2)/(C*r-s/2)*mp.fsum(f(v) for v in high))
        radial = (mp.fsum(v*f(v) for v in low+other)
                  + top/w*mp.fsum(v*f(v) for v in high))
        return left/nu, radial/(r*e)

    b0, s0 = mp.findroot(equations, (top/w+mp.mpf(".5"), 8))
    b, s = b0*e, s0*r*e
    assert 0 < b < 1 and 0 < s < 1
    first = [(-C*r*(L-2)-s/2)/M, mp.mpf(0), C*r/M]
    phi = [r*(L-1)+b-(2*r+b+s)*(L-1), -r, 2*r+b+s]
    u = [first, [(M*x-y)/(M*nu) for x, y in zip(first, phi)]]

    def compute(readouts, rows):
        terms, masks, adverse = [], [], []
        for p, c in product(range(L+1), range(1, L+1)):
            if p == c:
                continue
            x = (1, p, c)
            y = 1 if c > p else -1
            U = [dot(row, x) for row in rows]
            assert all(t for t in U)
            masks.append(tuple(z > 0 for z in U))
            z = [max(z, mp.mpf(0)) for z in U]
            m = y*dot(z, readouts)
            weight = top if c == L else w
            if m < 0:
                adverse.append((p, c, -m*weight, z[1]))
            terms.append((x, y*weight*f(m), z))
        g = [mp.fsum(d*z[j] for _, d, z in terms) for j in (0, 1)]
        h = [[mp.fsum(d*x[k] for x, d, z in terms if z[j] > 0)
              for k in range(3)] for j in (0, 1)]
        return g, h, masks, adverse

    g, h, masks, adverse = compute(a, u)
    assert max(map(abs, g)) < e**3
    assert [(p, c) for p, c, _, _ in adverse] == [(L-3, L-2)]
    energy, height = adverse[0][2:]
    ap = [x+eta*d for x, d in zip(a, g)]
    up = [[x+eta*aj*d for x, d in zip(row, direction)]
          for aj, row, direction in zip(a, u, h)]
    gp, _, next_masks, _ = compute(ap, up)
    assert masks == next_masks
    scale = 2*eta*M*r*w*w*((C-1)*(L-2)+(C+1)*L)
    assert gp[1] > 0 and gp[1]**2 > energy
    return (abs(s0/8-1), abs(gp[1]/scale-1), abs(height*M*e/(4*r)-1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for r in (28, 55, 96):
        with mp.workdps(110+3*r):
            errors = [check(L, d, r, step) for L, d, step in product(
                (4, 5, 6, 9), (1, 5, 50), (".0001", ".03"))]
            print(r, len(errors), "max relative error", mp.nstr(max(map(max, errors)), 7))
            assert max(map(max, errors)) < mp.mpf("1e-5")
