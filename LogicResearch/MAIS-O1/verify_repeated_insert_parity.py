"""Finite identities for REPEATED-INSERT-PARITY.md (no PA files)."""
from collections import Counter
from random import Random

from verify_dynamic_shifted_tables import packing


class Chain:
    def __init__(self, n, W, rng):
        self.n, self.W = n, W
        def word(length):
            return [rng.randrange(-1, 5) for _ in range(length)]
        self.base = word(rng.randint(1, W))
        self.ins = [None]+[[word(rng.randint(0, W)) for _ in range(3)] for _ in range(n)]
        self.length = [len(self.base)]
        for abc in self.ins[1:]:
            self.length.append(2*self.length[-1]+sum(map(len, abc)))
        if n <= 9:
            self.flat = [self.base]
            for a, b, c in self.ins[1:]:
                self.flat.append(a+self.flat[-1]+b+self.flat[-1]+c)

    def step(self, i, turn):
        a, b, _ = self.ins[i]
        return len(a)+turn*(self.length[i-1]+len(b))

    def path(self, root, p):
        n = self.n
        pbar = p+sum(len(self.ins[j][0]) for j in range(root+1, n+1))
        origin, address = {n: 0}, {n: 0}
        branch = {}
        for i in range(n, 0, -1):
            pos = pbar-origin[i]
            for turn in (0, 1):
                start = self.step(i, turn)
                if start <= pos < start+self.length[i-1]:
                    origin[i-1] = origin[i]+start
                    address[i-1] = 2*address[i]+turn
                    branch[i] = turn
                    break
            else:
                break
        d = min(origin)
        assert d <= root
        return pbar, d, origin, address, branch


def whole_hits(c, mask):
    hit = lambda x: next((i for i, label in enumerate(x)
                          if label >= 0 and mask >> label & 1), None)
    def first(options):
        return next((start+x for start, x in options if x is not None), None)
    full = [hit(c.base)]
    levels = [None]
    for i, (a, b, tail) in enumerate(c.ins[1:], 1):
        A, B, C = hit(a), hit(b), hit(tail)
        y = c.length[i-1]
        left = first([(0, B), (len(b), full[-1]), (len(b)+y, C)])
        levels.append((left, C))
        full.append(first([(0, A), (len(a), full[-1]), (len(a)+y, left)]))
    return full, levels


def sparse_turn(c, root, b, i, p, data, t, stats):
    pbar, d, origin, _, branch = data
    h = ((i-1)//b)*b
    theta = origin[i-1]+c.length[i-1]-pbar
    if h < d:
        stats["initial sparse"] += 1
        assert i-d <= b
        return theta+t
    assert all(branch[l] for l in range(h+1, i))
    extra = sum(len(c.ins[l][2]) for l in range(h+1, i))
    e = origin[h]+c.length[h]-(pbar-p)
    assert theta == e-p+extra
    if c.length[h] < b*c.W:
        assert theta <= 2*b*c.W
        stats["small sparse"] += 1
        return theta+t
    assert 1 <= theta <= 2*c.length[h]
    start, H = 13, 13+c.length[root]-p+17
    K = H+1
    position = K*(c.length[root]-1-p)+start+1+t+extra
    local = position-K*(c.length[root]-e)
    assert 0 <= local < H*c.length[h]
    assert local % H == start+theta+t
    stats["reversed reads"] += 1
    return local % H-start


def digit(t, z, F, M, l):
    """Read the periodic digit via an initial fragment, full cycles and tail."""
    length = F << (l+1)
    rotation = (z*M) % length
    initial = min(M, length-rotation) if rotation else 0
    q, trailing = divmod(M-initial, length)
    assert q in (M//length, max(0, M//length-1))
    if t < initial:
        index = rotation+t
    elif t < initial+q*length:
        index = (t-initial) % length
    else:
        index = t-initial-q*length
        assert index < trailing
    return int(index >= length//2)


def address(c, root, b, i, p, data, big, tau, stats):
    pbar, d, origin, address, turns = data
    n, W = c.n, c.W
    F, D = 1 << b, 1 << n
    C = 20*(b+1)*W
    J = 1 << (2000*C).bit_length()
    h = min(n, ((i-1)//b+1)*b)
    span = c.length[n] << h  # D times pi_h
    e = (origin[h]*D-address[h]*span)//D
    assert abs(e) <= 5*n*W
    v = (((e*D) % span-(pbar*D) % span) % span)//D
    U = span//D
    M = U << (b-(h-i+1))
    V = F*v
    assert 0 <= V <= F*M
    w = V % M
    theta = origin[i-1]+c.length[i-1]-pbar
    low = (origin[h]-pbar) % J
    for j in reversed(range(i, h+1)):
        low = (low+c.step(j, turns[j])) % J
    low = (low+c.length[i-1]) % J
    assert low == theta % J
    assert 0 < theta <= c.length[i-1]
    X = c.length[root]-p
    exact = theta+big+tau
    assert exact < X
    if M <= F*100*C:
        assert low+big+tau == exact <= 1000*C
        stats["small scales"] += 1
        return exact
    if i-1 > d:
        early = turns[i-1] == 0
    else:
        early = pbar-origin[d] < len(c.ins[d][0])
    assert (3*theta*F > M if early else 3*theta*F < 2*M)
    z = 1 if 4*w < M and early else -1 if 4*w > 3*M and not early else 0
    assert abs(theta*F-w-z*M) <= C*F
    residue = sum(digit(w, z, F, M, l) << l for l in range(J.bit_length()-1))
    assert residue == ((w+z*M)//F) % J
    gamma = (low-residue+J//2) % J-J//2
    assert abs(gamma) <= C+1
    correction = gamma+tau
    assert abs(correction) <= 2*C
    start = 13
    K = F*(start+X+17)+1
    pos = K*V+F*start+z*M+F*(big+correction)
    assert 0 <= pos < K*M*(F+1)
    within = pos % (K*M)
    assert within < (K-1)*M
    obtained = (within % (K-1))//F-start
    assert obtained == exact
    stats["wrap "+str(z)] += 1
    return obtained


def small_literal(rng, stats):
    for n in (3, 5, 8):
        for _ in range(12):
            c = Chain(n, 3, rng)
            for _ in range(25):
                b = rng.randint(1, 5)
                root = rng.randint(1, n)
                word = c.flat[root]
                p = rng.randrange(len(word))
                data = c.path(root, p)
                pbar, d, origin, offsets, branch = data
                suffix = word[p:]
                initial = c.flat[d][pbar-origin[d]:]
                for mask in range(32):
                    def first(w):
                        return next((j for j, a in enumerate(w) if a >= 0 and mask >> a & 1), None)
                    expected = first(suffix)
                    full, level = whole_hits(c, mask)
                    actual = first(initial)
                    if actual is None:
                        for i in range(d+1, root+1):
                            t = level[i][branch[i]]
                            if t is None:
                                continue
                            gap = origin[i-1]+c.length[i-1]-pbar
                            if not branch[i] and all(branch[j] for j in range(max(i-b, d+1), i)):
                                stats["sparse"] += 1
                                actual = sparse_turn(c, root, b, i, p, data, t, stats)
                                assert actual == gap+t
                            else:
                                if not branch[i]:
                                    assert full[max(0, i-b-1)] is None
                                opts = [0]+[u*c.length[j-1] for j in range(max(i-b, 1), i+1)
                                            for u in (1, 2)]
                                big = next(v for v in opts if 0 <= t-v <= (b+5)*c.W)
                                actual = address(c, root, b, i, p, data, big, t-big, stats)
                            break
                    assert actual == expected
                    stats["literal masks"] += 1


def long_positions(rng, stats):
    # All valid offsets of the form (4) can be tested without making them
    # winners under one joint activation. Concentrate on the wrap thresholds.
    for n in (36, 90, 160):
        for _ in range(13):
            c = Chain(n, rng.randint(1, 5), rng)
            for j in range(260):
                b = rng.randint(1, 12)
                root = rng.randint(n//2, n)
                i = rng.randint(8, root)
                width = c.length[i-1]
                offset = rng.choice([0, 1, width-1, width-2, rng.randrange(width)])
                turn = rng.randrange(2)
                if turn and not c.ins[i][2]:
                    turn = 0
                p = c.step(i, turn)+offset
                for l in range(i+1, root+1):
                    p += c.step(l, rng.randrange(2))
                data = c.path(root, p)
                if turn:
                    big, tau = 0, rng.randrange(len(c.ins[i][2]))
                else:
                    big = rng.choice([0, c.length[rng.randrange(max(1, i-b)-1, i-1)]])
                    tau = rng.randrange((b+5)*c.W+1)
                exact = address(c, root, b, i, p, data, big, tau, stats)
                assert exact == width-offset+big+tau
                stats["long addresses"] += 1


def dense_winners(rng, stats):
    for _ in range(340):
        c = Chain(92, 4, rng)
        b = rng.randint(2, 10)
        root = rng.randint(45, 92)
        i = rng.randint(30, root)
        j = rng.randint(i-b+1, i-1)
        available = [k for k in (0, 1) if c.ins[j][k]]
        if not available:
            continue
        slot = rng.choice(available)
        local = rng.randrange(len(c.ins[j][slot]))
        c.ins[j][slot][local] = 7
        # Skip the selected insertion on the starting path. The next
        # full sibling at i contains it, with a prior left turn at j-1.
        p = 0
        for level in range(1, root+1):
            turn = 1 if j <= level < i else 0 if level in (i, j-1) else rng.randrange(2)
            p += c.step(level, turn)
        data = c.path(root, p)
        full, steps = whole_hits(c, 1 << 7)
        assert full[j-2] is None and data[1] == 0
        assert all(steps[l][data[-1][l]] is None for l in range(1, i))
        tau = (len(c.ins[i][1])+sum(len(c.ins[l][0]) for l in range(j+1, i))
               +slot*len(c.ins[j][0])+local)
        big = slot*c.length[j-1]
        assert steps[i][0] == tau+big
        found = address(c, root, b, i, p, data, big, tau, stats)
        assert found == data[2][i-1]+c.length[i-1]-data[0]+steps[i][0]
        stats["long dense winners"] += 1


def check_sparse_boundary():
    # The chosen Y_2 starts at p, but C_3 extends the distance by one.
    c = Chain(4, 1, Random(146))
    c.ins = [None, [[], [], []], [[-1], [], []], [[], [], [-1]], [[], [1], []]]
    c.base = [-1]
    c.length = [1, 2, 5, 11, 23]
    p = 5
    data = c.path(4, p)
    assert data[1] == 2 and data[-1] == {4: 0, 3: 1}
    assert whole_hits(c, 2)[1][4][0] == 0
    assert sparse_turn(c, 4, 2, 4, p, data, 0, Counter()) == 6


def layout(rng, stats):
    for _ in range(70):
        G, R, jobs = rng.randint(1, 5), rng.randint(3, 15), rng.randint(1, 11)
        m = G*max(R, jobs)
        rows = [(rng.randrange(25), rng.randrange(32)) for _ in range(m)]
        cols = [(rng.randrange(65), 0) for _ in range(m)]
        lens = [100]*m
        P, C0, C1, lr, lc = packing(lens, rows, cols)
        for j in range(jobs):
            marker = rng.randrange(R)*C0
            for a in range(G):
                pos = P+C0*a*R+C1*(j*G+a)+marker
                i, k = a*R+marker//C0, j*G+a
                direct = rows[i][0]-rows[i][1]+cols[k][0]
                assert k*C1 <= pos < (k+1)*C1
                if 0 <= direct < lens[i]:
                    assert pos-(k*C1+lc[k][0]+i*C0+lr[i][0]) == direct
                    stats["padded reads"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    counts, random = Counter(), Random(538411)
    small_literal(random, counts)
    long_positions(random, counts)
    dense_winners(random, counts)
    layout(random, counts)
    check_sparse_boundary()
    for kind in ("wrap -1", "wrap 0", "wrap 1", "small scales", "sparse"):
        assert counts[kind] > 0, kind
    print(dict(counts))
