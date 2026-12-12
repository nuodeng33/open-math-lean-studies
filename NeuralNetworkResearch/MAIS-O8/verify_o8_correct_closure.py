"""High precision evaluations of CORRECT-GATE-CLOSURE.md."""
from itertools import product
from mpmath import mp

from verify_o8_quiet_stretches import dot, grid, advance, norm2

mp.dps = 90


def evaluate(state, data, weights, eta):
    a, u = state
    g, h = [mp.zero]*2, [[mp.zero]*3 for _ in a]
    r = [mp.zero]*2
    loss = mp.zero
    active = [set(), set()]
    margins = {}
    for x, weight in zip(data, weights, strict=True):
        y = 1 if x[2] > x[1] else -1
        signed = [dot(row, x) for row in u]
        assert all(t != 0 for t in signed)
        z = [max(t, mp.zero) for t in signed]
        m = y*dot(a, z)
        margins[x] = m
        e = mp.exp(-abs(m))
        loss += weight*(max(-m, mp.zero)+mp.log1p(e))
        beta = weight*(e if m >= 0 else 1)/(1+e)
        for j in range(2):
            if z[j] > 0:
                active[j].add(x)
                r[j] += beta
                g[j] += beta*y*z[j]
                h[j] = advance(h[j], beta*y, x)
    new = advance(a, eta, g), [advance(u[j], eta*a[j], h[j]) for j in range(2)]
    return new, active, loss, sum((x*y)**2 for x, y in zip(a, r)), norm2(g), margins


def test(length, diversity, eta, exponent):
    lam = mp.mpf(10)**(-exponent)
    A = lam**mp.mpf("-0.75")
    data = grid(length, False)
    i, k = (1, length-1, length), (1, length, length-1)
    weights = [diversity/length**2+(1-diversity)*(x[2] == length)/length for x in data]
    wi, wk = weights[data.index(i)], weights[data.index(k)]
    C, D = dot(i, k), norm2(k)

    def line(a, b):
        H = mp.mpf(10*length)
        return (a-(length-1)*(b-a)-H*(2*length-1), H+b-a, H)

    m = mp.log(wk/lam-1)
    b = 2*eta*A*lam*D
    start = (A, -A), [line(eta*A*lam*C/2, b), line(-1, b+m/A)]
    nxt, on, loss, d, q, old = evaluate(start, data, weights, eta)
    _, after, final, d1, q1, now = evaluate(nxt, data, weights, eta)
    assert on == [{i, k}, {k}] and after == [{k}, {k}]
    assert abs(old[k]-m) < mp.mpf("1e-45")
    assert abs(now[k]-m-2*eta*A*A*lam*D) < mp.mpf("1e-8")
    assert now[i] == 0
    assert abs(final-loss-wi*mp.log(2)) < 2*lam
    assert d+d1 < 3*mp.sqrt(lam) and q+q1 < 1000*lam**mp.mpf("2.5")
    assert (nxt[0][0]*wi/2)**2 > 10**8
    return 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("strict closure examples", sum(test(*args) for args in product(
        (4, 5, 6, 10), (mp.mpf("0.01"), mp.mpf("0.7"), mp.one),
        (mp.one/2048, mp.one/64), (14, 20, 26))))
