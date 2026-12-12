"""SPECTRAL-PATH-COUNTS.md. Use mpmath only to choose advice.
Every acceptance test, correction and recovered scalar uses integers.
The test also stores V and full solutions for independent checks.
"""
from collections import Counter
from math import isqrt
from random import Random
from mpmath import mp

rng, stats = Random(121303), Counter()
n, H = 64, 8
scale = 1 << (64*H)
mp.prec = 64*H+4*n


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def rounded(x, den):
    return (2*x+den)//(2*den)


def transform(x, lengths, direction, solve=False):
    y = list(x)
    base = 0
    for b in lengths:
        for j in (range(1, b) if direction == 1 else range(b-2, -1, -1)):
            i = base+j
            y[i] += 2*y[i-direction] if solve else -2*x[i-direction]
        base += b
    return y


def decomposition(lengths):
    assert sum(lengths) == n and H == isqrt(n)
    left, right, ps = [], [], []
    base = 0
    for b in lengths:
        # R is I minus a double child edge, inverted, on this block.
        r = mp.matrix([[2**(i-j) if i >= j else 0 for j in range(b)] for i in range(b)])
        u, sigma, vt = mp.svd_r(r)
        assert sigma[1] < 2**H
        if sigma[0] > 2**H:
            left.append([mp.mpf(0)]*base+list(u[:, 0])+[mp.mpf(0)]*(n-base-b))
            right.append([mp.mpf(0)]*base+list(vt[0, :])+[mp.mpf(0)]*(n-base-b))
            t = int(mp.ceil(mp.log(sigma[0], 2)))
            ps.append((t, int(mp.floor(mp.mpf(2)**(2*t)/sigma[0]))))
        base += b
    indices = [(j, e) for j, (t, _) in enumerate(ps) for e in list(range(0, t, H))+[t]]
    assert sum(t for t, _ in ps) <= 3*n
    return left, right, ps, indices


class Side:
    def __init__(self, cols, indices, lengths, direction):
        self.direction, self.lengths, self.idx = direction, lengths, indices
        # Disjoint supports give maximum-volume rows and diagonal T.
        self.I = [max(range(n), key=lambda i: abs(col[i])) for col in cols]
        self.T = [int(mp.nint(scale/col[i])) for i, col in zip(self.I, cols)]
        self.V, self.B, Err = [], [], []
        for j, e in indices:
            sc = [v*(1 << e) for v in cols[j]]
            v = [int(mp.floor(u)) for u in sc]
            self.V.append(v)
            bv = transform(v, lengths, direction)
            assert max(map(abs, bv)) <= 5
            self.B.append(bv)
            Err.append([int(mp.nint((v[i]-sc[i])*scale)) for i in self.I])
        self.Err = list(zip(*Err))

    def full(self, x):
        return transform(x, self.lengths, self.direction, True)

    def short(self, x, c):
        return self.full([a-sum(col[i]*q for col, q in zip(self.B, c))
                          for i, a in enumerate(x)])

    def collect(self, c):
        totals = [0]*len(self.I)
        for (j, e), x in zip(self.idx, c):
            totals[j] += x << e
        return totals

    def normalize(self, x, w, c):
        assert max(map(abs, w+c)) < 2**(16*H+2)
        assert w == self.short(x, c)
        totals = self.collect(c)
        beta = [totals[j]+rounded(t*(scale*w[i]+dot(err, c)), scale**2)
                for j, (t, i, err) in enumerate(zip(self.T, self.I, self.Err))]
        out = []
        for z, (j, e) in enumerate(self.idx):
            a = abs(beta[j]) >> e
            if z+1 < len(c) and self.idx[z+1][0] == j:
                a %= 1 << (self.idx[z+1][1]-e)
            out.append(-a if beta[j] < 0 else a)
        assert self.collect(out) == beta
        w1 = self.short(x, out)
        assert max(map(abs, w1+out)) < 2**(16*H)
        y = self.full(x)
        assert all(w1[i]+sum(v[i]*a for v, a in zip(self.V, out)) == y[i]
                   for i in range(n))
        stats["normalizations"] += 1
        stats["noncanonical"] += out != c
        return w1, out


def test(lengths):
    left, right, ps, idx = decomposition(lengths)
    A = Side(left, idx, lengths, 1)
    C = Side(right, idx, lengths, -1)
    Z = []
    for (j, e), v in zip(idx, A.V):
        row = []
        t, p = ps[j]
        for (k, f), b in zip(idx, C.B):
            z = scale*dot(v, b)
            if j == k:
                z -= rounded((scale*p) << (e+f), 1 << (2*t))
            assert abs(z) <= scale*(7*n+2)
            row.append(z)
        Z.append(row)
    for rep in range(30):
        masks, pairs = [], []
        for side in (A, C):
            parts = [[0]*n, [0]*n]
            for i in range(n):
                if rng.randrange(2):
                    parts[rng.randrange(2)][i] = 1
            x = [a+b for a, b in zip(*parts)]
            old = []
            for y in parts:
                # Valid noncanonical input witnesses.
                c = [rng.randint(-16, 16) for _ in idx]
                w = side.short(y, c)
                assert max(map(abs, w+c)) < 2**(16*H)
                old.append((w, c))
            w, c = ([v+u for v, u in zip(l, r)] for l, r in zip(*old))
            w, c = side.normalize(x, w, c)
            masks.append(x)
            pairs.append((w, c))
        x, y = masks
        (w, c), (v, d) = pairs
        pc, pd = A.collect(c), C.collect(d)
        shift = max([64*H]+[2*t for t, p in ps])
        exact = dot(w, y)+dot(c, [dot(b, v) for b in A.B])
        approx = dot(c, [dot(row, d) for row in Z]) << (shift-64*H)
        for i, (t, p) in enumerate(ps):
            approx += (p*pc[i]*pd[i]) << (shift-2*t)
        expected = dot(A.full(x), y)
        assert expected == dot(x, C.full(y)) == exact+rounded(approx, 1 << shift)
        stats["scalar checks"] += 1
    stats["blocks with corrections"] += len(ps)
    stats["empty arrays"] += not idx


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for ls in ([64], [33, 31], [18, 17, 15, 14], [8]*8):
        test(ls)
    print(dict(stats))
