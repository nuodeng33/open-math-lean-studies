"""Finite checks for POLYNOMIAL-CAP-DRIFT.md, not an infinite trajectory proof."""
from fractions import Fraction as F
from itertools import product
from math import exp, log1p
from random import Random
from verify_o8_residual_clock import simulate, norm2, dot, shifted


def partition(quiet, T):
    n = len(quiet)-1
    q = [i for i, flag in enumerate(quiet) if flag]
    stops = sorted(set(q+[0, n]))
    for s, e in zip(stops, stops[1:]):
        if quiet[s] and quiet[e] and e-s <= T:
            yield s, e, "short"
        elif e-s < T:
            yield s, e, "remainder"
        else:
            while e-s >= 2*T:
                yield s, s+T, "long"
                s += T
            yield s, e, "long"


def partitions():
    count = 0
    for m in range(1, 12):
        for bits in product((0, 1), repeat=m):
            for T in (2, 3, 6):
                through = tails = 0
                for i, j, kind in partition(bits, T):
                    assert i == through and j > i
                    if kind == "short":
                        assert bits[i] and bits[j] and j-i <= T
                        assert not any(bits[i+1:j])
                    elif kind == "long":
                        assert T <= j-i <= 2*T
                        assert not any(bits[i+1:j])
                    else:
                        assert not i or j == m-1
                        assert j-i < T
                        tails += 1
                    through = j
                assert through == m-1 and tails <= 2
                count += 1
    return count


def arithmetic():
    for c in [F(1,2), F(1,16), F(1,2**16)]:
        for H in [1, 2, 5, 10, 2**50]:
            t = c/H**4
            gamma = c/H**2
            eta = c**10/H**38
            T = t**-7
            assert eta*H*H*T == c*t*t
            assert eta*T <= c*gamma
            assert eta**2*T**2*t**-4 <= c**2
            assert (t+eta*H*H)*H**4 <= 2*c


def loss(rows, state):
    total = 0.
    for (_, label, weight), z in zip(rows, state.z, strict=True):
        u = -label*dot(z, state.a)
        total += weight*(max(0.,u)+log1p(exp(-abs(u))))
    return total


def check(rows, states, eta, B):
    H = max(1., *(norm2(s.a)**.5 for s in states),
            *(max(z) for s in states for z in s.z))
    gamma = .125/H**2
    h = 1/(8*H)
    def W(a):
        return sum(max(t*t-h*h, 0.) for t in a)
    hits = [0, 0, 0]
    for s, e in zip(states, states[1:]):
        D = s.W
        P = deep = hidden = 0.
        for (_, y, w), z, z1, beta in zip(rows, s.z, e.z, s.beta, strict=True):
            if y*dot(z, s.a) > 1:
                P += beta
                hits[0] += 1
            else:
                for a, gate in zip(s.a, z, strict=True):
                    if gate>0 and gate>=gamma*abs(a):
                        deep += a*a*beta
                        hits[1] += 1
                    elif gate>0:
                        hits[2] += 1
            hidden += y*beta*dot(s.a, shifted(z1, z, -1))
        large = sum(a*g for a,g in zip(s.a, s.g, strict=True) if abs(a)>h)
        assert large+1e-10 >= .75*P-8*H**2*deep-gamma*D
        assert W(e.a)-W(s.a)+1e-10 >= 2*eta*large
        Q = norm2(s.g)
        assert abs(hidden) <= eta*B*B*D+1e-10
        assert loss(rows,s)-loss(rows,e)+1e-10 >= (
            eta*Q+hidden-eta**2*4*B*B*H*H*(Q+D))
    return hits


def trajectories():
    rng = Random(627)
    hits = [0, 0, 0]
    steps = switches = 0
    for L, eps, scale in product((4, 5, 6), (.02,.2,1.), (.3,1.,6.)):
        rows = [((1,p,c), 1 if p<c else -1, eps/L**2+(1-eps)*(c==L)/L)
                for p in range(L+1) for c in range(1,L+1) if p!=c]
        for _ in range(10):
            eta = .002
            a = tuple(rng.gauss(0,scale) for _ in range(2))
            u = tuple(tuple(rng.gauss(0,scale) for _ in range(3)) for _ in range(2))
            states, flips, _ = simulate(rows, scale, eta, a, u)
            counts = check(rows, states, eta, 2*L+1)
            hits = [a+b for a,b in zip(hits, counts, strict=True)]
            steps += len(states)-1
            switches += flips
    assert min(hits)>0 and switches>0
    return steps, switches, hits


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    arithmetic()
    print("quiet partitions", partitions())
    print("steps, switching steps, light/deep/shallow counts", trajectories())
