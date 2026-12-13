"""Fast exact lists for FINITE-EXCEPTION-SELECTION.md (width one).

Enumerate isolated rational exceptions by angular sweeps, without a
full-grid scan per candidate ray. No floating point or simulation.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from functools import cmp_to_key

from verify_o8_bounded_offsets import add, cmp, data, dot, mul, prim
from verify_o8_isolated_sieve import classify_gradient


def normals(L):
    D = data(L)
    origin = (0, 0, 0)
    feature = [mul(y, x) for x, y in D]
    top = [g if g[2] == L else origin for g in feature]
    for i, ((_, p, c), _) in enumerate(D):
        rows = defaultdict(list)
        for j, ((_, a, b), _) in enumerate(D):
            if i == j:
                continue
            s, t = prim((b-c, p-a))
            rows[s, t].append((j, 1))
            rows[-s, -t].append((j, -1))
        keys = sorted(rows, key=cmp_to_key(cmp))
        r, v = add(keys[-1], keys[0])
        assert (r, v) != (0, 0)
        active = [j for j, ((_, a, b), _) in enumerate(D) if (a-p)*r+(b-c)*v > 0]
        H = tuple(sum(feature[j][k] for j in active) for k in range(3))
        T = tuple(sum(top[j][k] for j in active) for k in range(3))
        initial = H, T
        for s, t in keys:
            tied = rows[s, t]
            for j, sign in tied:
                if sign < 0:
                    H = (H[0]-feature[j][0], H[1]-feature[j][1], H[2]-feature[j][2])
                    T = (T[0]-top[j][0], T[1]-top[j][1], T[2]-top[j][2])
            if tied[0][0] > i:  # indices appended in increasing order
                u = (-s*p-t*c, s, t)
                yield u, H, T, [D[i]]+[D[j] for j, _ in tied]
            for j, sign in tied:
                if sign > 0:
                    H = (H[0]+feature[j][0], H[1]+feature[j][1], H[2]+feature[j][2])
                    T = (T[0]+top[j][0], T[1]+top[j][1], T[2]+top[j][2])
        assert initial == (H, T)


def detect(L):
    probe = (1, (L+1)//2, 0)
    count, live = 0, 0
    isolated, persistent, all_bad, probe_bad = set(), set(), defaultdict(list), defaultdict(list)
    for u, H, T, ties in normals(L):
        count += 1
        # (0,-1,1) has a strictly positive pairing with every
        # label-corrected feature. Thus H=0 exactly on supporting rays.
        if H == (0, 0, 0):
            continue
        B, top = dot(u, H), dot(u, T)
        assert top >= 0
        if top == 0:
            if B == 0:
                persistent.add(u)
            continue
        if B > 0:
            continue
        eps = Q(L*top, L*top-B)
        live += 1
        isolated.add(eps)
        G = add(mul(top, H), mul(-B, T))
        assert dot(G, u) == 0
        def weight(x):
            return top-B if x[2] == L else top
        if classify_gradient(u, G, ties, weight) == 'other':
            all_bad[eps].append(u)
            if dot(u, probe) >= 0:
                probe_bad[eps].append(u)
    return count, live, isolated, persistent, all_bad, probe_bad


def compare(L):
    # Compare complete sets, not merely counts, with the direct scan.
    from verify_o8_bounded_offsets import multitied
    from verify_o8_isolated_sieve import classify
    D = data(L)
    probe = (1, (L+1)//2, 0)
    n, _, roots, persist = multitied(L)
    count, live, isolated, persistent, a, p = detect(L)
    assert (count, live) == (n, sum(map(len, roots.values())))
    assert set(roots) == isolated and set(persist) == persistent
    slow = {(e, u) for e, rays in roots.items() for u in rays if classify(u, e, L, D) == 'other'}
    assert slow == {(e, u) for e in a for u in a[e]}
    assert {(e, u) for e, u in slow if dot(u, probe) >= 0} == {(e, u) for e in p for u in p[e]}
    print('direct agreement', L, count, live, len(slow))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--length', type=int)
    cli.add_argument('--detail', action='store_true')
    cli.add_argument('--diversity', type=Q, help='exact rational, e.g. 1/50')
    opt = cli.parse_args()
    if opt.length is None:
        for L in range(4, 11):
            compare(L)
    for L in (range(7, 18) if opt.length is None else [opt.length]):
        if L < 4:
            raise ValueError('L must be at least 4')
        count, live, iso, per, a, p = detect(L)
        print('L', L, 'rays', count, 'isolated', len(iso), 'E+', len(p), 'Eall', len(a))
        if opt.length is None:
            assert not {Q(1, 50), Q(1, 5)} & a.keys()
        if opt.detail:
            print('persistent (handle separately)', sorted(per))
            for e in sorted(a):
                print(e, 'all', sorted(a[e]), 'probe', sorted(p.get(e, [])))
        if opt.diversity is not None:
            if not 0 < opt.diversity <= 1:
                raise ValueError('Require 0 < diversity <= 1')
            print(opt.diversity, 'in E+', opt.diversity in p, 'in Eall', opt.diversity in a)
            print('Isolated tests only. See FINITE-EXCEPTION-SELECTION.md for persistent rays and the step promise.')
