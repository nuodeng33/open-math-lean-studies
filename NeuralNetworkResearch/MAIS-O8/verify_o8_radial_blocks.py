"""Finite checks for RADIAL-BLOCK-COST.md. Run with assertions enabled.

Includes exact finite-word checks and floating point tests at prescribed
states. These are algebra tests, not simulations of orbit recurrence,
a certification of the limiting proof or numerical step thresholds.
"""
from fractions import Fraction as Q
from itertools import pairwise, product
from math import exp, hypot, sqrt
from random import Random


def pos(x):
    return max(0, x)


def logistic(m):
    e = exp(-abs(m))
    return (e if m >= 0 else 1)/(1+e)


def compressed():
    rng = Random(482131)
    blocks = 0
    skips = 0
    for _ in range(500):
        n = 120
        f = [2**rng.randrange(16) for _ in range(n+1)]
        vals = [rng.randrange(200) for _ in range(n+1)]
        deleted = []
        kept = set(range(n+1))
        cost = sum(pos(y-x) for x, y in pairwise(vals))
        i = 0
        while i < n:
            if rng.randrange(3):
                j = min(i+1+rng.randrange(15), n)
                deleted.append((i, j))
                k = min(range(i, j+1), key=lambda x: f[x])
                kept.difference_update(range(i+1, j))
                kept.add(k)
                seg = vals[i:j+1]
                dd = max(max(seg[:b+1])-x for b, x in enumerate(seg))
                assert max(seg)-min(seg) <= seg[-1]-seg[0]+2*dd
                blocks += 1
                i = j
            else:
                i += 1
        retained = sorted(kept)
        starts = [0]
        h = [0]*(n+1)
        K = 8
        for i in retained:
            prev = f[starts[-1]]
            if f[i] > K*prev or prev > K*f[i]:
                starts.append(i)
                skips += 1
            h[i] = f[starts[-1]]
        for i, j in pairwise(retained):
            h[i+1:j] = [min(h[i], h[j])]*(j-i-1)
        for i in range(n+1):
            assert h[i] <= K*f[i]
            if i in kept:
                assert f[i] <= K*h[i]
        rise = sum(f[j]**2 for i, j in pairwise(starts) if f[j] > f[i])
        assert (K*K-1)*sum(f[i]**2 for i in starts) <= K*K*(f[0]**2+rise)
        assert sum(abs(y*y-x*x) for x, y in pairwise(h)) <= 2*sum(f[i]**2 for i in starts)
        for a, b in deleted:
            meets = sum(i < b and j > a for i, j in pairwise(starts))
            assert meets <= 2
        assert cost >= vals[-1]-vals[0]
    return blocks, skips


def compare_rise():
    """Compare arbitrary pairs satisfying the size conditions in (9)."""
    rng = Random(811312)
    high = opens = up = 0
    trials = 12000
    for _ in range(trials):
        H = 10**rng.uniform(-6, -1)
        t = rng.uniform(1, 2)*H
        t1 = 4*H
        u = rng.uniform(1, 2)
        u1 = rng.uniform(0.75, 1)*u
        L = H*10**rng.uniform(-5, 1)
        M2 = 10**rng.uniform(1, 6)
        gx = gy = gain = 0
        for i in range(8):
            # sign 1 is W. Every W margin starts nonnegative.
            sign = 1 if i % 2 else -1
            z = 10**rng.uniform(-6, 3)
            z1 = pos(z+rng.uniform(-1, 1)*L/H)
            b = z*t/u*rng.uniform(0, 1) if sign == 1 else z*t/u*rng.uniform(0, 3)
            b1 = pos(b+rng.uniform(-1, 1)*L)
            opens += int(z1 == 0 or b1 == 0)
            a = t*z-u*b
            c = t1*z1-u1*b1
            assert c-a >= H*z-6*L-1e-12
            betax, betay = logistic(sign*M2*a)/8, logistic(sign*M2*c)/8
            gx += sign*betax*z
            gy += sign*betay*z1
            if H*z >= 6*L:
                assert sign*(betax-betay) >= -1e-12
            if sign == 1 and H*z >= 12*L+4/M2:
                assert betay <= betax/2 + 1e-14
                gain += betax*z
                high += 1
        assert gx >= gy + gain/2 - 14*L/H - 1e-10
        up += int(gy > 0)
    return trials, high, opens, up


def projection_forces():
    """Strong adverse derivative in (16), using actual logistic weights."""
    rng = Random(710771)
    trials = 0
    up = down = 0
    for _ in range(12000):
        u = rng.uniform(1, 2)
        v = 10**rng.uniform(-10, -1.5)
        lower_case = bool(rng.randrange(2))
        lower = v*rng.uniform(1.01, 2) if lower_case else v*rng.uniform(.2, .5)
        # A,b,c are anchor strong height, current weak height, current strong height.
        rows = []
        eps = .01
        a = rng.uniform(.2, .5)
        b = a/lower
        c = min(v*b, a)*rng.uniform(.75, 1)
        rows.append((1, a, b, c))
        a = rng.uniform(.1, .2)
        b = a/(2*lower) if lower_case else (a+eps)*rng.uniform(1.1, 1.4)/v
        c = max(a, v*b) + rng.uniform(0, .1)
        rows.append((-1, a, b, c))
        for i in range(6):
            sign = rng.choice((-1, 1))
            a = 10**rng.uniform(-4, 5)
            if sign == 1:
                b = max(a/lower, a/v)+rng.random()/v
                c = pos(a-rng.random()*.2)
            else:
                b = min(a/lower, a/v)*rng.random()
                c = a+rng.random()*.2
            rows.append((sign, a, b, c))
        # A C gate outside J_s can be inactive or newly positive.
        # Its anchor height tends to zero and it does not define the cap.
        n_cap = len(rows)
        for fresh in (0, .001):
            a = .001
            rows.append((-1, a, min(fresh/v, a/lower) if fresh else 1e-4/lower, fresh))
        cap = min([1]+[(a+eps)/b for sign, a, b, c in rows[:n_cap] if sign == -1 and b])
        assert cap >= lower and ((cap < v) != lower_case)
        M2 = 10**rng.uniform(0, 4)
        g = residual = 0
        for sign, a, b, c in rows:
            assert abs(c-a) <= 1
            mu = sign*u*(v*b-c)
            if c == 0:
                continue
            assert mu >= -1e-9
            beta = logistic(M2*mu)/len(rows)
            residual += beta
            g -= sign*beta*c
            if sign == 1 and cap < v:
                assert (1-cap/v)*c <= 1+mu/u+1e-10
            if sign == -1 and lower > v:
                assert (lower/v-1)*c <= 2+2*mu/u+1e-10
        upper_error = pos(1-cap/v)*pos(-g)
        lower_error = pos(lower/v-1)*pos(g)
        assert upper_error + lower_error <= 120*residual+1e-13
        up += int(upper_error > 1e-14)
        down += int(lower_error > 1e-14)
        trials += 1
    return trials, up, down


def near_gate_projection():
    """Exact C-gate inequality outside J_s, including reversed weak signs."""
    tests = negative = no_lower_clip = 0
    for u, w, x, b, lower, cap in product(
            (Q(1, 2), Q(1), Q(3)), (Q(-1, 32), Q(1, 512), Q(1, 16)),
            (Q(0), Q(1, 2000), Q(1, 100)), (0, 1, 4, 1024),
            (Q(0), Q(1, 2048), Q(1, 256)), (Q(1, 128), Q(1, 8), Q(1))):
        m = min(cap, max(lower, w/u))
        anchor = lower*b
        chi = x
        margin = u*x-w*b
        projection = x-m*b
        if m == lower:
            assert projection >= x-anchor
        else:
            no_lower_clip += 1
            assert projection >= margin/u
            assert projection >= x-anchor-chi-pos(-margin)/u
        negative += int(margin < 0)
        tests += 1
    return tests, negative, no_lower_clip


def deficit(u, w, m):
    return (w-u*m)**2 / ((1+m*m)*(hypot(u, w)+(u+m*w)/hypot(1, m)))


def frozen(P, u, lower, upper):
    r = sqrt(pos(P-u*u))
    a = deficit(u, r, upper) if r > upper*u else 0
    b = deficit(u, r, lower) if r < lower*u else 0
    return a, b


def two_radii():
    rng = Random(777427)
    small = big = exits = increases = 0
    K = 100
    for step in range(32000):
        u = rng.uniform(1.1, 1.95)
        w = 10**rng.uniform(-6, -1.1)
        lower = w*rng.uniform(.02, 1.15)
        upper = lower + rng.uniform(.01, 1.1)*w
        w1 = w*10**rng.uniform(-1.4, .42)
        if step % 7 == 0:
            w1 = -w1
        R = u*u+w*w
        osc = rng.choice([0, 10**rng.uniform(-13, -4)])
        R1 = R + rng.choice((-1, 1))*osc
        u1 = sqrt(R1-w1*w1)
        assert 1 < u1 < 2
        p = min(R, R1) - K*osc
        q = max(R, R1) + K*osc
        du = u1-u
        sq = du*du+(w1-w)**2
        low1 = w1/u1
        if abs(du) <= 2*osc:
            assert p/(u1*u1) <= R/(u*u)+1e-14
            assert q/(u1*u1) >= R/(u*u)-1e-14
            small += 1
        else:
            assert abs(du) <= 2*(w+abs(w1))*abs(w-abs(w1))+1e-14
            big += 1
        a0 = frozen(p, u, lower, upper)[0]
        a1 = frozen(p, u1, lower, upper)[0]
        b0 = frozen(q, u, lower, upper)[1]
        b1 = frozen(q, u1, lower, upper)[1]
        lhs = pos(a1-a0) + pos(b1-b0)
        rhs = pos(1-upper*u/w)*pos(-du) + pos(lower*u/w-1)*pos(du)
        assert lhs <= rhs + 80*sq+1e-13
        m = min(upper, max(lower, low1))
        assert abs(deficit(u1, w1, m)-a1-b1) <= 500*(osc+sq)+1e-13
        exits += int(w1 < 0)
        increases += int(lhs > 1e-12)
        eps = rng.random()+.01
        variation = rng.uniform(-.2, .2)
        upper1 = 1/max(1, 1/upper+variation/eps)
        m1 = min(upper1, max(lower, low1))
        if upper1 >= lower and m != m1:
            assert abs(upper1-upper) <= abs(w1*variation/eps)+1e-14
    return small, big, exits, increases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("compressed blocks and scale changes", compressed())
    print("rise tests, high gates, mask changes, positive ends", compare_rise())
    print("projection tests, adverse upper and lower", projection_forces())
    print("near gate tests, negative margins and above floor", near_gate_projection())
    print("small and large du, sign exits and deficit increases", two_radii())
