"""Exact finite checks for RECIPROCAL-HEIGHTS.md. Not an orbit classification."""
from fractions import Fraction as Q
from random import Random
from verify_o8_quiet_stretches import advance, dot, norm2

rng = Random(753202)


def exits():
    count = 0
    for sign in (-1, 1):
        data = [(1, 0, 2), (1, 4, 3), (1, 3, 1), (1, 2, 3)]
        eta, B = Q(1, 1024), 9
        for _ in range(75):
            initial = (Q(100), Q(rng.randrange(-3, 5)), Q(rng.randrange(-3, 5)))
            u = initial
            a = Q(sign*rng.randrange(1, 24), 32)
            A = abs(a)
            right = lambda x: sign*(x[2]-x[1]) > 0
            W = max(dot(u, x) for x in data if not right(x))
            V = Z = squares = Q(0)
            start = a*a
            for _ in range(100):
                assert all(dot(u, x) > 0 for x in data)
                A = max(abs(a), A)
                h = (Q(0),)*3
                for x in data:
                    mass = Q(rng.randint(1, 3) if right(x) else rng.randint(6, 9), 24)
                    y = 1 if x[2] > x[1] else -1
                    h = advance(h, y*mass, x)
                    V += eta*abs(a)*mass
                    Z += max(0, eta*a*y*mass*dot(initial, x))
                da = eta*dot(u, h)
                u = advance(u, eta*a, h)
                a += da
                if a*sign <= 0:
                    assert a*a <= da*da
                    break
                squares += da*da
            else:
                raise AssertionError("no exit")
            price = start+2*Z+squares
            assert price+V*V/2 <= 2*W*V+B*B*eta*A*V
            assert A*A <= price+B*B*V*V
            assert norm2(tuple(x-y for x, y in zip(initial, u))) >= V*V/2
            count += 1
    return count


def bins():
    trials = kept = observations = 0
    for mode in range(3):
        for _ in range(125):
            n = rng.randrange(5, 30)
            p = [Q(rng.randrange(1, 9), 8) for _ in range(n)]
            P = sum(p)
            a = [[Q(rng.randrange(-20, 20), 8) for _ in p] for _ in range(2)]
            r = [[w*Q(rng.randrange(1, 7), 8) for w in p] for _ in a]
            if mode:
                p = [Q(1)]*n
                P = sum(p)
                hot = rng.randrange(n)
                r[0] = [Q(1, n*n)]*n
                r[0][hot] = Q(1, 2)
                r[1] = [Q(1)]*n
                a[0] = [Q(3)]*n
                a[1] = [Q(rng.choice((1, -1)), n if mode == 1 else 20*n) for w in p]
            mass = list(map(sum, r))
            f2 = [[(x*y)**2 for x, y in zip(aa, rr)] for aa, rr in zip(a, r)]
            cost = sum(m*sum(x*x*y for x, y in zip(aa, rr))
                       for m, aa, rr in zip(mass, a, r))
            for aa in a:
                cost += 2*(P*sum(x*y*y for x, y in zip(p, aa))
                           - sum(x*y for x, y in zip(p, aa))**2)
            q, delta = Q(1, 8), Q(1, 128)
            removed = 0
            for j in (0, 1):
                assert sum(abs(x*y) for x, y in zip(a[j], r[j]))**2 <= cost
                for k in range(n):
                    weight = f2[j][k]
                    if r[j][k] < q*mass[j] or weight < delta*cost:
                        removed += weight
                        continue
                    kept += 1
                    assert cost <= weight/delta
                    assert mass[j] <= r[j][k]/q
                    if mass[j] > P/24:
                        continue
                    other = 1-j
                    good = Q(0)
                    for i in range(n):
                        if r[j][i]*P > 6*mass[j]*p[i]:
                            continue
                        assert r[other][i] >= p[i]/4
                        if p[k]*P*sum((v[k]-v[i])**2 for v in a) > 6*cost:
                            continue
                        if P*mass[other]*a[other][i]**2 > 24*cost:
                            continue
                        good += p[i]
                    assert 2*good >= P
                    observations += 1
            assert removed <= (q+2*delta/q)*cost
            trials += 1
    assert observations >= 100
    return trials, kept, observations


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("first reversal inequalities", exits())
    print("blocks, retained pairs, simultaneous observations", bins())
