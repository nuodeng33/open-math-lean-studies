"""Finite checks of the matrix menu and the companion-matrix thresholds.
All arithmetic is exact. This is not the proof of the uniform statements.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict

def profile(zeros, r):
    x = [F(1)] + [F(0)] * (r-1)
    for j in zeros:
        for k in range(r-1, 0, -1):
            x[k] -= x[k-1] / 2**j
    return x

def direct(r, p, zeros, n):
    """Expand the selected root by solving (u-a*t)*w + w^2 = x*t^p."""
    x = profile(zeros, r)
    h = p+n
    total = [defaultdict(F) for _ in range(h+1)]
    for i, c in enumerate(x):
        a = 2**i
        hist = [{} for _ in range(h+1)]
        for j in range(p, h+1):
            row = defaultdict(F)
            if j == p:
                row[1] += c
            for l, v in hist[j-1].items():
                row[l+1] += a*v
            for m in range(p, j-p+1):
                for l, v in hist[m].items():
                    for z, w in hist[j-m].items():
                        row[l+z+1] -= v*w
            hist[j] = row
            for k, v in row.items():
                total[j][k] += v
    cost = 0
    trailing = 0
    out = []
    ratio = F(0)
    for j in range(n+1):
        row = total[p+j]
        s = sum(a * 2**(i*j) for i,a in enumerate(x))
        assert row[j+1] == s and (s == 0) == (j in zeros)
        trailing = trailing + 1 if s == 0 else 0
        price = max([0] + [l for l,w in row.items() if w])
        cost = max(cost, price)
        ratio = max(ratio, F(price, p+j))
        if j >= r-1:
            assert cost == j+1-trailing
            assert ratio == F(j+1-trailing,p+j-trailing)
            out.append(cost)
    return out

def cover(r, N):
    # Begin at n=r-1. Enumerate attainable zero patterns, not a grid of weights.
    n = r+N-2
    patterns = [set(s) for l in range(r) for s in combinations(range(n+1),l)]
    for g in range(1,r):
        masks = set()
        for s in patterns:
            mask = sum(1 << i for i in range(N)
                       if set(range(r+i-g,r+i)) <= s)
            masks.add(mask)
        assert max(m.bit_count() for m in masks) == r-g
        # Exact minimum set cover by subset dynamic programming.
        states, target, steps = {0}, 2**N-1, 0
        while target not in states:
            states = {a|b for a in states for b in masks}
            steps += 1
            assert steps <= N
        assert steps == (N+r-g-1)//(r-g)

def companion(p,D):
    # Newton sums for X^p-uX-u have nonnegative coefficients.
    # Store a positive leading coefficient together with its u order.
    limit = D*p*(p-1)+p
    data = [(0,p)] + [None]*(p-2) + [(1,p-1)]
    best, idx, seen = F(0), [], {}
    for i in range(1,limit+1):
        if i >= p:
            terms = [x for x in [data[i-p],data[i-p+1]] if x is not None]
            if not terms:
                data.append(None)
            else:
                low = min(v for v,_ in terms)
                data.append((low+1,sum(x for v,x in terms if v == low)))
        if data[i] is not None:
            v,lead = data[i]
            assert lead > 0
            score = F((2*i-1)*D-v,i)
            if score > best:
                best,idx = score,[i]
            elif score == best:
                idx.append(i)
        if i in (limit-p-1,limit-p,limit-1,limit):
            seen[i] = tuple(idx)
    q = limit-p
    assert seen == {q-1:(q-1,),q:(q,),limit-1:(q,limit-1),limit:(limit,)}
    return seen


def first_jet_62(patch):
    # Exact closed walks on two 21-cycles. We keep the Gaussian parts,
    # count of steps, t-degree and u-degree. The patch has t-degree 2.
    from math import comb
    data = defaultdict(lambda: [0,0])
    for block in range(2):
        for start in range(21):
            paths = {(start,0,0): 1}
            for k in range(1,64):
                new = defaultdict(int)
                for (at,i,deg), mult in paths.items():
                    if i+1 <= 63:
                        new[((at+1)%21,i+1,deg+(at==20))] += mult
                    if patch and block == 0 and at == 18 and i+2 <= 63:
                        new[(0,i+2,deg)] += mult
                paths = new
                for (at,i,deg),mult in paths.items():
                    if at != start:
                        continue
                    rot = (deg*block)%4
                    price = (2*k-1)*3-deg
                    scale = (-1)**(k-1)*(comb(2*k-2,k-1)//k)
                    data[i,price][rot%2] += (-1)**(rot//2)*mult*scale
    d = [0]*64
    for (i,cost), parts in data.items():
        if any(parts):
            d[i] = max(d[i],cost)
    return d

def sharp():
    left,right = first_jet_62(False),first_jet_62(True)
    assert left[21] == 122 and not any(left[22:63])
    assert right[62] == 361
    def loc(d,q):
        h = max(F(d[i],i) for i in range(1,q+1))
        return (h,[i for i in range(1,q+1) if d[i] == h*i])
    assert loc(left,62) == (F(122,21),[21])
    assert loc(right,62) == (F(361,62),[62])
    assert loc(left,63) == loc(right,63) == (F(372,63),[63])
    print('Common first jet: distinct maxima at 62, equal at 63. Exact cycle test PASS.')

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    sharp()
    count = 0
    for r in range(2,7):
        for p in range(r+1,r+4):
            for delta in range(5):
                end = r-1+delta
                for length in range(r):
                    zeros = set(range(end-length+1,end+1))
                    direct(r,p,zeros,2*r+6)
                    count += 1
        cover(r,8)
    print('Direct expansions:',count,'profiles. Cost, maximal ratios and power readings agree.')
    print('All zero patterns at r=2..6, N=8. Minima by exact cover agree.')
    for p in range(2,43):
        for D in (2,3,4):
            gates = companion(p,D)
            if (p,D) == (42,3):
                print('Companion at (42,3):',gates)
    print('123 companion matrices. All four threshold tests PASS.')
