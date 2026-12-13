"""Examples of the unnormalized gap and the transported cone, at 100 digits."""
from verify_o8_moving_direction import mp, M, data, evaluate, norm


def info(th, rows, eta):
    after, z, f, g, _, beta = evaluate(th, 2, rows, eta)
    H = mp.diag([v*(1-v/w) for v, (_, _, w) in zip(beta, rows)])
    M0 = z.T*H*z
    eig, lines = mp.eigsy(M0)
    p = lines[:, 1]
    d = eig[1]-eig[0]
    assert abs(d*d-((M0[0, 0]-M0[1, 1])**2+4*M0[0, 1]**2)) <= M("1e-60")
    return after, p, M0, d, z, g


def run(L, S, cross):
    rows = data(L)
    eta = M(".0002")
    # Limiting disjoint columns split along the third antidiagonal.
    z0 = [[max(0, M("3.5")-x[1]-x[2]), max(0, x[1]+x[2]-3)] for x, y, w in rows]

    def grad(j, a):
        return mp.fsum(w*y*z[j]/(1+mp.exp(y*a*z[j]))
                       for z, (x, y, w) in zip(z0, rows))

    def curvature(j, a):
        return mp.fsum(w*z[j]**2/(2+2*mp.cosh(a*z[j]))
                       for z, (x, y, w) in zip(z0, rows))

    u, v = [mp.findroot(lambda a: grad(j, a), (0, 1)) for j in (0, 1)]
    scale = mp.sqrt(curvature(0, u)/curvature(1, v))
    r = S*scale+1
    hidden = [M("3.5")*S, -S, -S, -3*r+(1 if cross else -1), r, r]

    def obj(x, y):
        return tuple(evaluate(mp.matrix([x/S, y/r]+hidden), 2, rows, eta)[3])

    a, b = mp.findroot(obj, (u, v))
    x = mp.matrix([a/S, b/r]+hidden)
    a1, p, M0, d, z, g = info(x, rows, eta)
    assert norm(g) < M("1e-78")
    assert M(".001") < d/S < 100
    assert (M0[0, 1] > 0) == bool(cross)
    if cross:
        assert M(".00001") < M0[0, 1]/S < 100
    _, pp, M1, _, _, _ = info(a1, rows, eta)
    assert norm(M0-M1) < 1
    assert norm(p*p.T-pp*pp.T)*d <= 2*norm(M0-M1)
    # Independent actual update at a second common-mask endpoint.
    for sign in (1, -1):
        y = x+mp.matrix([p[0]-sign*M(".98")*p[1],
                         p[1]+sign*M(".98")*p[0]]+[M(".02")]*6)/S**5
        v1, _, _, _, zz, _ = info(y, rows, eta)
        assert all((a > 0) == (b > 0) for a, b in zip(z, zz))
        change = v1-a1
        assert abs(mp.fdot(pp, change[:2, :]))**2*2 >= norm(change)**2
        assert norm(change) > M(".00000001")*S*S*norm(y-x)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    count = 0
    for L in (4, 5, 7):
        for scale in (10**4, 10**6, 10**8):
            for cross in (0, 1):
                run(L, M(scale), cross)
                count += 2
    print(f"PASS {count} cone pairs near a curvature collision at {mp.dps} digits")
