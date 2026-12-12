"""DIRECTIONAL-MOVEMENT.md: reproducible finite checks, Python -B."""
from collections import Counter
from fractions import Fraction as Q
from math import sqrt, isclose
from verify_o8_lagged_gain import ordinary_rows, trajectory, dot, vecdiff

counts = Counter()


def test_path(rows, width, scale, eta, N=5):
    path = list(trajectory(rows, width, scale, eta))
    v, E, P, W = [], [], [], []
    for k in range(len(path)-1):
        a, z, m, b, _, g, _ = path[k]
        _, z1, m1, b1, _, g1, _ = path[k+1]
        change = [vecdiff(r, l) for l, r in zip(z, z1)]
        vel = [[aj*sum(y*u*x[h] for (x, y, _), u, r in zip(rows, b, z) if r[j] > 0)
                for h in range(3)] for j, aj in enumerate(a)]
        for t in range(width):
            mass = sum(u for u, r in zip(b, z) if r[t] > 0)
            assert dot(vel[t], vel[t])+1e-11 >= (a[t]*mass)**2/2
        E.append(sum(dot(x, x) for x in vel))
        v.append(dot(g, g))
        S = cost = work = 0.
        for i, (x, y, _) in enumerate(rows):
            bound = max(state[3][i] for state in path[k:k+N+1])
            for j, aj in enumerate(a):
                r = change[i][j]/eta
                inc = dot(vel[j], x)
                diff = r-inc*(z[i][j] > 0)
                assert diff >= -1e-8
                work += y*b[i]*aj*r
                cost += bound*(aj*r)**2
                S -= y*b[i]*aj*diff
                if diff > 1e-7:
                    counts["beneficial" if y*aj > 0 else "adverse"] += 1
        W.append(work)
        P.append(cost)
        assert isclose(work, E[k]-S, abs_tol=1e-8)
        assert work**2 <= width*cost+1e-8
        J = dot(vecdiff(b, b1), vecdiff(m1, m))
        B = max(sum(x) for x, _, _ in rows)
        assert J <= (1e-8+40*B**2*width*eta*
                     (v[k]+dot(g1, g1)+eta*(E[k]+cost)))
        counts["identities"] += 1
    for t in range(1, len(v)):
        for s in range(max(0, t-N), t):
            X = sum(v[s:t+1])
            Y = sum(E[s:t])
            Z = sum(P[s:t])
            end = sum(y*b*dot(path[s][0], vecdiff(zt, zs)) for (_, y, _), b, zt, zs
                      in zip(rows, path[t][3], path[t][1], path[s][1]))/eta
            gap = abs(end-sum(W[s:t]))
            bound = eta*sqrt(X*Y)+sqrt(eta*Z*(X+eta*(Y+Z)))
            assert gap <= 1e-8+100*B**2*width*N**2*bound
            counts["lag comparisons"] += 1


def grid():
    for L in range(4, 25):
        h = (L+1)//2
        for p, c in [(h, 1)]+[(p, c) for c in range(1, L+1) for p in range(c)]:
            r = Q(p+c, h)
            assert c-abs(1-r)*(1+Q(1, 16*h)) >= 5*r/16
            counts["tilted inputs"] += 1
        for c in range(1, L):
            for p in range(c+1, L+1):
                assert L*(1+h*p) >= p-c
                counts["negative inputs"] += 1
        for w in (Q(1, 8*L), Q(1, 16), Q(5, 16), Q(1), Q(5)):
            for shift in (Q(5, 16), Q(3, 4), Q(27)):
                assert w-max(0, w-shift) >= min(w, Q(5, 16))
                counts["probe gap"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for L in (4, 5, 6):
        for width in (1, 2, 6):
            for eps in (.02, 1.):
                for scale, eta in ((.025, .03), (.1, .003), (5., .001), (20., .004)):
                    test_path(ordinary_rows(L, eps), width, scale, eta)
    grid()
    assert counts["beneficial"] and counts["adverse"]
    print(dict(counts))
