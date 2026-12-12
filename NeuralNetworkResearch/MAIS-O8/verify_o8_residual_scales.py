"""Exact finite arc clocks, cut selection and perturbations. No limit test."""
from fractions import Fraction as Q
from random import Random
from collections import Counter
from verify_o8_residual_clock import dot, shifted, norm2

rng = Random(917280)


def windows(masks, N):
    cuts = []
    for left in range(0, len(masks)-N+1, N):
        block = masks[left:left+N]
        tag, f = Counter(block).most_common(1)[0]
        inds = [i for i, val in enumerate(block, left) if val == tag]
        cuts.append(inds[f//2])
    return list(zip(cuts, cuts[1:]))


def median_cuts():
    checks = 0
    for _ in range(230):
        l = rng.randrange(2, 9)
        N = rng.randrange(8*l, 20*l)
        T = rng.randrange(1, 12*N)
        masks = rng.choices(range(l), k=T)
        q = [rng.randrange(0, 2**rng.randrange(1, 70)) for _ in range(l)]
        blocks = windows(masks, N)
        assert T-sum(b-a for a, b in blocks) <= 3*N
        for a, b in blocks:
            assert N <= 4*l*(b-a) and b-a <= 2*N
            S = sum(q[v] for v in masks[a:b])
            for v in (masks[a], masks[b]):
                assert 4*l*masks[a:b].count(v) >= N
                assert (b-a)*q[v] <= 8*l*S
            checks += 1
    print("median windows", checks)


def arcs():
    # Powers with large ratios. Integer coordinates use a common denominator.
    points = [(1, 0, 1), (1, 2, 1), (1, 4, 3), (1, 1, 4), (1, 3, 2)]
    sign = [1, -1, -1, 1, -1]
    steps = changes = scales = zero = peels = 0
    for _ in range(200):
        T = rng.randint(30, 250)
        w = tuple(rng.randint(-1000, 1000) for _ in range(3))
        start = w
        b = [1 << rng.randrange(14) for x in points]
        s = rng.choice((-1, 1))
        alpha = [0]*len(points)
        S = active_time = 0
        vals = []
        for t in range(T+1):
            heights = [max(0, dot(x, w)) for x in points]
            active = [i for i, z in enumerate(heights) if z]
            r = sum(b[i] for i in active)
            vals.append((heights, active, r))
            if t == T:
                break
            S += r
            if not r:
                zero += 1
                continue
            active_time += 1
            steps += 1
            for i in active:
                alpha[i] += b[i]
            d = tuple(sum(s*sign[i]*b[i]*points[i][k] for i in active) for k in range(3))
            assert s*(d[2]-d[1]) >= r and 2*norm2(d) >= r*r
            w = shifted(w, d, 1)
        changes += sum(v[1] != u[1] for v, u in zip(vals, vals[1:]))
        if not S:
            continue
        h = Q(S, T)
        assert sum(alpha) == S
        assert Q(h*active_time, S) <= 1
        assert all(Q(alpha[i], S) <= b[i]/h for i in range(len(points)))
        displacement = shifted(w, start, -1)
        average = tuple(sum(s*sign[i]*alpha[i]*points[i][k] for i in range(len(points)))
                        for k in range(3))
        assert displacement == average and 2*norm2(average) >= S*S
        scales += 1
        for i, weight in enumerate(b):
            if weight > max(vals[0][2], vals[-1][2]):
                assert vals[0][0][i] == vals[-1][0][i] == 0
                peels += 1
        for a, end in windows([tuple(v[1]) for v in vals], 20):
            z0, z1 = vals[a][0], vals[end][0]
            gain = sum(s*y*weight*(r-l) for l, r, y, weight in zip(z0, z1, sign, b))
            assert abs(gain) <= 81*(vals[a][2]+vals[end][2])*sum(v[2] for v in vals[a:end])
    assert min(steps, changes, scales, zero, peels) > 0
    print("arc steps, changed masks, nonzero paths, skipped steps, endpoint tests",
          steps, changes, scales, zero, peels)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    median_cuts()
    arcs()
