"""Finite replay for MIXED-SWITCH-INTERVALS.md.

Use python -B verify_o8_mixed_switch_intervals.py with assertions.
The tests of ranks, lookbacks and constants are exact. Logistic paths
exercise finite identities only, without a claim that a particular
chosen simulation realizes a mark or meets the theorem's step bound.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import sqrt
from random import Random
from verify_o8_same_row_returns import basis, proj
from verify_o8_residual_clock import simulate, norm2, dot, shifted


def grid(L):
    return [(1, p, c) for p in range(L+1) for c in range(1, L+1) if p != c]


def determinant(u, v, w):
    return ((v[1]-u[1])*(w[2]-u[2])-(v[2]-u[2])*(w[1]-u[1]))


def ranks():
    """If three heights are small, all heights are bounded by a grid multiple."""
    independent = singular = 0
    for L in (4, 5, 6):
        xs = grid(L)
        for a, b, c in combinations(xs, 3):
            det = determinant(a, b, c)
            if not det:
                singular += 1
                continue
            independent += 1
            for x in xs:
                nums = determinant(x, b, c), determinant(a, x, c), determinant(a, b, x)
                assert sum(map(abs, nums)) <= 6*L*L*abs(det)
                assert tuple(det*e for e in x) == tuple(
                    sum(u*v for u, v in zip(nums, col)) for col in zip(a, b, c))
    return independent, singular


def lookbacks():
    recent = old = 0
    for F in (2, 3, 4, 5):
        for bits in product((0, 1), repeat=11):
            charged = set()
            paid = set()
            for k in range(F, len(bits)-1):
                if not bits[k] or bits[k+1]:
                    continue
                events = [i for i in range(k-F, k) if not bits[i] and bits[i+1]]
                if events:
                    assert events[-1] not in charged
                    charged.add(events[-1])
                    recent += 1
                else:
                    assert all(bits[k-F:k])
                    assert not paid.intersection(range(k-F, k))
                    paid.update(range(k-F, k))
                    old += 1
    for L in range(4, 65):
        B, n = 2*L+1, L*L
        c = Q(1, 64*B**2*n)
        F = 1024*B**4*n**2
        assert 2*B**4*n**2*(17*c*c+Q(16, F)) < Q(1, 16)
    return recent, old


def endpoints():
    """Check the absorptions of the endpoint terms in (15)–(16)."""
    count = 0
    for h, k3, k4, C in product((1, 100), (8, 21), (10, 200), (4, 200)):
        k5 = 32*(k3+k4+1)
        budget = (2*k5+C+2)*h*h+1
        eps = Q(1, 128*(k3+k4+1))
        eta = Q(1, 10**6*k5)
        # A_b^2 < M^2/4, eps*Q >= M^2/2.
        assert 1/(8*eps)-Q(k4, 4) >= k3*Q(5, 4)
        # Appended jump or budget violation, normalized by A_b^2.
        assert 1/(10**4*eta) >= k5
        assert budget/(h*h) > (1+eps)*k5 + C + eta
        assert Q(k5, 4) >= 6*k3+k4+1
        assert 2*eta*k3 < Q(1, 4)
        count += 1
    return count


def projected(rows, states, eta):
    checks = active_new = partner = 0
    for j in (0, 1):
        l = 1-j
        for i, s0 in enumerate(states[:-1]):
            sign = 1 if s0.a[j] > 0 else -1
            unseen = [h for h, z in enumerate(s0.z) if z[j] == 0]
            if not unseen:
                continue
            witness = max(unseen, key=lambda h: dot(rows[h][0], s0.u[j]))
            entered = {h for h in unseen if any(s.z[h][j] > 0 for s in states[i:-1])}
            P = basis(rows[h][0] for h in sorted(entered | {witness}))
            v = (0, -sign, sign)
            for k in range(i, len(states)-1):
                s, f = states[k], states[k+1]
                # Exact decomposition of the signed sector of the radial identity.
                old = new_partner = 0.
                new_j = (0., 0., 0.)
                new_motion = 0.
                for h, ((x, y, w), z, beta) in enumerate(zip(rows, s.z, s.beta)):
                    if h not in unseen:
                        old += y*beta*dot(s.a, z)
                    else:
                        new_partner += y*beta*s.a[l]*z[l]
                        if z[j] > 0:
                            active_new += 1
                            new_j = shifted(new_j, x, eta*s.a[j]*y*beta)
                            new_motion += eta*abs(s.a[j])*beta
                du = shifted(f.u[j], s.u[j], -1)
                corr = shifted(du, new_j, -1)
                dr2 = norm2(proj(f.u[j], P))-norm2(proj(s.u[j], P))
                da2 = norm2(f.a)-norm2(s.a)
                rhs = (2*eta*(old+new_partner)+dr2-norm2(proj(du, P))
                       -2*dot(proj(s.u[j], P), corr)+eta**2*norm2(s.g))
                assert abs(da2-rhs) < 2e-9
                if s.a[j]*sign > 0:
                    assert dot(v, proj(new_j, P)) >= new_motion-1e-9
                if s.a[l]*sign < 0 and all(
                        s.z[h][l] == 0 for h in unseen if rows[h][1] == sign):
                    assert new_partner >= -1e-10
                    partner += int(new_partner > 0)
                checks += 1
    return checks, active_new, partner


def trajectories():
    rng = Random(714389)
    count = [0, 0, 0]
    for L, eps, scale in product((4, 5, 6), (.2, 1.), (.2, 3.)):
        rows = [(x, 1 if x[2] > x[1] else -1,
                 eps/L**2+(1-eps)*(x[2] == L)/L) for x in grid(L)]
        for _ in range(8):
            u = tuple(tuple(rng.gauss(0, scale) for _ in range(3)) for _ in range(2))
            a = tuple(rng.gauss(0, 2) for _ in range(2))
            eta = .005
            states, _, _ = simulate(rows, scale, eta, a, u)
            count = [x+y for x, y in zip(count, projected(rows, states, eta))]
    assert min(count) > 0
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("independent and collinear triples", ranks())
    print("lookbacks to openings and persistent activations", lookbacks())
    print("endpoint choices", endpoints())
    print("identities, newly active contributions, positive partner terms", trajectories())
