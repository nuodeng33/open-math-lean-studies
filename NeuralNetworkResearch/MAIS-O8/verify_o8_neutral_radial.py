"""Check equations in NEUTRAL-RADIAL-BOUND.md at finite precision and over Q."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

from mpmath import mp

from verify_o8_bounded_offsets import add, data, dot, mul, n2

stats = Counter()


def cone():
    # Positive, zero and negative mutual product r-h, with both
    # orientations allowed in the scalar recurrence.
    for r, h in product((Q(1, 4), Q(1), Q(2)), repeat=2):
        xi = min(r, h)/32
        for eta in (Q(1, 10), Q(1, 128)):
            t = eta**2
            kap = t*(r+h)/2
            for y, frac, s, v in product((Q(1), Q(3)), (Q(0), Q(1, 2), t*h),
                                          (-1, 0, 1), (-1, 0, 1)):
                Z = y*frac
                d = Z-y
                Y1 = -y+(kap**2+t*r)*d+s*xi*t
                Z1 = abs(Z+t*h*d+v*xi*t)
                assert -Y1 >= (1+t*r/4)*y
                assert 2*Z1 <= -Y1
                stats['invariant cones'] += 1
                stats['nonpositive dot'] += r <= h


def sample(power, side, offset, eta):
    # The L=5 tied ray is not a generated trajectory. Use arbitrary
    # perturbations at that actual endpoint and two simultaneous steps.
    rows = data(5)
    X = (1, 0, 3)
    base = (48, -5, -16)
    assert [x for x, y in rows if dot(x, base) == 0] == [X]
    k0 = tuple(mp.fsum(y*x[i] for x, y in rows if dot(x, base) > 0)/50
               for i in range(3))
    k1 = add(k0, mul(mp.mpf(1)/50, X))
    close = lambda x: abs(x) < mp.mpf('1e-70')
    assert close(n2(k0)-n2(k1)) and dot(k0, X) < 0 < dot(k1, X)

    kap = eta**2*n2(k0)/2
    scale = mp.sqrt((2-kap)*100/(eta*sum(max(dot(x, base), 0)**2 for x, y in rows)))
    ref = mul(scale, base)
    V = tuple(mp.fsum(max(dot(x, ref), 0)*x[i] for x, y in rows)/100
              for i in range(3))
    assert close(dot(V, ref)*eta-(2-kap))
    k = k1 if side > 0 else k0
    c = dot(k, X)
    g = add(k, mul(-c/n2(X), X))
    r, h = n2(g), c*c/n2(X)
    P = mp.mpf(10)**(-power)
    z = side*P**2*eta/100
    w = add(mul(z/n2(X), X), mul((-kap*P/eta+offset*P**2)/r, g))
    w = add(w, mul(P*mp.mpf('0.7'), base))
    start = add(ref, w)

    def step(a, u):
        active = [(x, y, dot(u, x)) for x, y in rows if dot(u, x) > 0]
        F = tuple(mp.fsum(y*x[i]/(1+mp.exp(y*a*gate))
                          for x, y, gate in active)/25 for i in range(3))
        coef = eta*mp.fsum(gate*mp.tanh(a*gate/2)/(2*a)
                            for x, y, gate in active)/25
        A = a+eta*dot(u, F)
        v = add(u, mul(eta*a, F))
        kk = k1 if dot(u, X) > 0 else k0
        Vb = mul(1/a, add(kk, mul(-1, F)))
        err = add(u, mul(-1, ref))
        gain = n2(add(v, mul(-1, ref)))+A*A-n2(err)-a*a
        formula = ((a+A)**2+(2*coef-4+eta**2*n2(kk))*a*a
                   - 2*eta*a*a*dot(Vb, err)-2*eta**2*a**3*dot(kk, Vb)
                   + eta**2*a**4*n2(Vb))
        assert close(gain-formula)
        stats['distance identities'] += 1
        return A, v

    mid, u1 = step(P, start)
    P1, u2 = step(mid, u1)
    end, _ = step(P1, u2)
    assert mid < 0 < P1 and end < 0 and dot(u1, X)*side > 0
    Z = eta*c*z/n2(X)
    Z1 = eta*abs(c*dot(u2, X))/n2(X)
    d, d1 = P+mid, P1+end
    eP = P1-P-kap*d
    eY = d1-Z1-(d-Z)-(kap**2+eta**2*r)*d
    signed = eta*c*dot(u2, X)/n2(X)
    eZ = signed-Z-eta**2*h*d
    assert close(abs(signed)-Z1)
    stats['side changes'] += signed < 0
    assert abs(eP-4*eta*P*dot(V, w)-eta**2*P**2*dot(k, V)) < 10**8*P**3
    assert abs(eY-kap*eP+2*eta**2*P**2*dot(g, V)) < 10**8*P**3
    assert abs(eZ+2*eta**2*c*P**2*dot(X, V)/n2(X)) < 10**8*P**3
    stats['pair expansions'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    mp.dps = 120
    cone()
    for args in product((13, 19, 25), (-1, 1), (-10000, -1, 0, 1, 10000),
                        (mp.mpf('0.1'), mp.mpf('0.01'), mp.mpf('0.001'))):
        sample(*args)
    print(dict(stats))
    assert all(stats.values())
