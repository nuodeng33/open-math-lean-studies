"""Finite checks of curvature and expansion on the explicit tilted strip."""
import mpmath as mp
from itertools import product

mp.mp.dps = 110


def dot(x, y):
    return mp.fsum(a*b for a, b in zip(x, y, strict=True))


def norm(x):
    return mp.sqrt(dot(x, x))


def pair(L, denominator, r, d, v):
    M = mp.root(r, 5)
    C, h = 10*L, mp.exp(-r)
    nu, s = h*h, 8*r*h
    d = mp.mpf(d)/2
    v = mp.mpf(v)/(4*C)
    a = M*(1+d/r)
    first = [(-C*r*(L-2)-(L-3)-s/2)/M, 1/M, C*r/M]
    phi = [(L-1)*(-r-s), -r, 2*r+s]
    second = [(M*q-y)/(M*nu) for q, y in zip(first, phi)]
    base = [-nu*a+nu*M*v/r, a]+first+second
    J = r*r/(M*M*h**3)
    scale = mp.mpf('0.001')
    w = 1/(mp.mpf(denominator)*L*L)

    def forward(x):
        b, a = x[:2]
        inc = [0]*8
        slow = weak = 0
        for p, c in product(range(L+1), range(1, L+1)):
            if p == c:
                continue
            weight = w if c != L else w+(1-1/mp.mpf(denominator))/L
            y = 1 if c > p else -1
            data = (1, p, c)
            z1, z2 = max(0, dot(data, x[2:5])), max(0, dot(data, x[5:]))
            # Coordinates ordered weak readout, strong readout, two hidden rows.
            column = [z2, z1]+[a*t if z1 else 0 for t in data]+[b*t if z2 else 0 for t in data]
            f = 1/(1+mp.exp(y*(a*z1+b*z2)))
            beta, curvature = weight*f, weight*f*(1-f)
            weak += curvature*z2*z2
            slow += curvature*dot(column[1:], column[1:])
            inc = [u+scale*y*beta*col for u, col in zip(inc, column)]
        return [xi+dx for xi, dx in zip(x, inc)], weak, slow

    delta = M*nu/(r*40*C)
    shift = [delta]+[delta*(i-4)/24 for i in range(1, 8)]
    second = [a+b for a, b in zip(base, shift)]
    assert norm(shift[1:]) < shift[0]
    u, weak, slow = forward(base)
    v, weak2, slow2 = forward(second)
    diff = [b-a for a, b in zip(u, v)]
    expansion = -diff[0]/shift[0]
    assert expansion > 1 and norm(diff[1:]) < abs(diff[0])
    assert min(weak, weak2)/2 <= expansion/scale <= 2*max(weak, weak2)
    assert max(slow/weak, slow2/weak2) < mp.mpf('1e-8')
    assert mp.mpf('.1') < weak/(J*w*C*C) < 10
    return expansion


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for r in (18, 30, 45):
        xs = [pair(L, denom, r, d, v) for L, denom, d, v in
              product((4, 6, 8), (1, 50), (-1, 0, 1), (-.5, 0, .5))]
        print("r", r, "pairs", len(xs), "min expansion", mp.nstr(min(xs), 5))
