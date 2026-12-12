"""Finite replay for DYNAMIC-SHIFTED-TABLES.md. Use Python with assertions."""
from collections import Counter, defaultdict
from random import Random
import sys

from verify_binary_column_suffixes import make_rows
from verify_literal_pair_formulas import compile_pair, evaluate
from verify_shifted_literal_digits import T, read
from verify_sparse_event_differences import OFF


def inverse(order):
    result = [None]*len(order)
    for rank, i in enumerate(order):
        result[i] = rank
    return result


def packing(lengths, rows, shifts):
    """Return strides and the left/right pads of all row and column blocks."""
    m = len(rows)
    assert m == len(shifts) == len(lengths)
    P0, Q0 = map(sum, zip(*rows))
    P1, Q1 = map(sum, zip(*shifts))
    C0 = 1 + sum(lengths) + P0 + Q0
    C1 = m*C0 + 1 + P1 + Q1
    lr = [(P0-a+b, 1+sum(lengths)-n+Q0-b+a)
          for (a, b), n in zip(rows, lengths)]
    lc = [(P1-d+e, 1+Q1-e+d) for d, e in shifts]
    assert all(l >= 0 and r >= 0 and l+n+r == C0
               for (l, r), n in zip(lr, lengths))
    assert all(l >= 0 and r >= 0 and l+m*C0+r == C1 for l, r in lc)
    return P0+P1, C0, C1, lr, lc


def rectangle(m, u, p, c0, c1, i, k):
    """Static block offsets, marker positions, and actual high/low selectors."""
    h = 1 << ((m.bit_length()-1)//2)
    v = m//u
    a, x = divmod(i, u)
    b, y = divmod(k, v)
    if u <= h:
        w, t = u, h//u
        q, s = divmod(y, t)
        r, jump = x, c1*t
    else:
        w, t = h//v, v
        q, r = divmod(x, w)
        s, jump = y, c0*w
    first = p + c0*a*u + c1*b*v
    offsets = [first + j*jump for j in range(m//h)]
    markers = [c0*x+c1*y for y in range(t) for x in range(w)]
    for l, right in zip(markers, markers[1:]):
        assert right-l-1 in (c0-1, (c1-m*c0)+(m-w)*c0+c0-1)
    low = s*w+r
    assert offsets[q]+markers[low] == p+c0*i+c1*k
    assert offsets[-1]+markers[-1] < m*c1
    return offsets, markers, q, low


def literal_reads(stats):
    m = 4
    words = [[1, 0, 1, 1], [0, 1, 0], [0, 1, 0, 1], [1, 1, 0]]
    rows = [(0, 1), (1, 0), (2, 1), (0, 0)]
    shifts = [(1, 0), (0, 1), (2, 0), (1, 1)]
    p, c0, c1, lr, lc = packing(list(map(len, words)), rows, shifts)
    U = [z for i, (l, r) in enumerate(lr) for z in [0]*l+words[i]+[0]*r]
    W = [z for l, r in lc for z in [0]*l+U+[0]*r]
    assert len(W) == m*c1
    blank = (OFF, 0, 0)
    flips = [(OFF, 0, x ^ y) for x, y in zip(W, W[1:]+[0])]
    cache = {}
    for u in (1, 2, 4):
        for i, (a, b) in enumerate(rows):
            for k, (d, e) in enumerate(shifts):
                offsets, markers, q, low = rectangle(m, u, p, c0, c1, i, k)
                got = []
                for off in offsets:
                    key = (off, tuple(markers))
                    if key not in cache:
                        template = [blank]*(1+markers[-1])
                        for j, pos in enumerate(markers):
                            template[pos] = (j, W[0], 0)
                        left = flips + [blank]*(off+len(template))
                        right = [blank]*off + template + [blank]*len(W)
                        cache[key] = compile_pair(left, right)
                    hit, value = cache[key]
                    assert evaluate(hit, 1 << low)
                    got.append(evaluate(value, 1 << low))
                    assert got[-1] == W[off+markers[low]]
                    stats["literal reads"] += 1
                pos = a-b+d-e
                if 0 <= pos < len(words[i]):
                    assert got[q] == words[i][pos]
                    stats["valid coordinates"] += 1
                else:
                    stats["unused cells"] += 1


def partitions(m, rng, degree):
    # Identity first to generate extra collisions on concentrated requests.
    return [list(range(m))]+[rng.sample(range(m), m) for _ in range(degree-1)]


def route(m, requests, rng, cap, degree, stats, forced=None):
    """Replay the rounds by counting all candidates before making choices."""
    assert len(requests) <= m
    L = m.bit_length()-1
    pairs = sorted(set(requests))
    stats["duplicate requests"] += len(requests)-len(pairs)
    row_count = Counter(i for i, k in pairs)
    groups = defaultdict(list)
    for i, k in pairs:
        groups[1 << (row_count[i]-1).bit_length()].append((i, k))
    routed = {}
    for u, jobs in groups.items():
        v = m//u
        assert max(Counter(k for i, k in jobs).values()) <= 2*v
        rp = forced if forced else partitions(m, rng, degree)
        cp = partitions(m, rng, degree)
        ir, ic = list(map(inverse, rp)), list(map(inverse, cp))
        first = {}
        jobs_left = jobs
        for stage in range(2):
            pending = jobs_left
            for t in range(L+1):
                if not pending:
                    break
                if t:
                    stats["later rounds"] += len(pending)
                choices, count, column = {}, Counter(), Counter()
                for pair in pending:
                    i, k = pair
                    if stage == 0:
                        bins = [(p, perm[i]//u) for p, perm in enumerate(ir)]
                    else:
                        bins = [(first[pair], p, perm[k]//v)
                                for p, perm in enumerate(ic)]
                    choices[pair] = bins
                    count.update(bins)
                    column.update((key, k) for key in bins)
                leftover = []
                for pair in pending:
                    i, k = pair
                    for key in choices[pair]:
                        if stage == 0:
                            if count[key] > cap*u or column[key, k] > 2*cap:
                                stats["rejected row bins"] += 1
                                continue
                            first[pair] = key
                        else:
                            if count[key] > 2*cap*cap:
                                stats["rejected column bins"] += 1
                                continue
                            (p, row_bin), z, col_bin = key
                            name = (u, p, z, row_bin, col_bin)
                            x, y = ir[p][i], ic[z][k]
                            assert (x//u, y//v) == (row_bin, col_bin)
                            assert rp[p][x] == i and cp[z][y] == k
                            routed[pair] = name, x, y, rp[p], cp[z]
                        break
                    else:
                        leftover.append(pair)
                assert 2*len(leftover) <= len(pending)
                pending = leftover
            assert not pending
            if stage == 0:
                assert max(Counter(first.values()).values()) <= cap*u
                assert max(Counter((name, k) for (i, k), name in first.items())
                           .values()) <= 2*cap
    assert max(Counter(z[0] for z in routed.values()).values(), default=0) <= 2*cap*cap
    stats["distinct pairs"] += len(pairs)
    return [routed[pair] for pair in requests]


def check_tables(m, requests, lengths, rows, shifts, bit, rng, cap, stats):
    routes = route(m, requests, rng, cap, 10, stats)
    tables, answers = {}, []
    for (i, k), (name, x, y, rp, cp) in zip(requests, routes):
        u, r, c, _, _ = name
        if (u, r, c) not in tables:
            tables[u, r, c] = packing([lengths[j] for j in rp],
                                      [rows[j] for j in rp],
                                      [shifts[j] for j in cp])
        p, c0, c1, lr, lc = tables[u, r, c]
        offsets, markers, q, low = rectangle(m, u, p, c0, c1, x, y)
        # Locate the addressed character without expanding the two tables.
        col, in_col = divmod(offsets[q]+markers[low], c1)
        row, in_row = divmod(in_col-lc[col][0], c0)
        inner = in_row-lr[row][0]
        assert cp[col] == k and rp[row] == i
        assert 0 <= inner < lengths[i]
        assert inner == rows[i][0]-rows[i][1]+shifts[k][0]-shifts[k][1]
        answers.append(bit(i, inner))
        stats["virtual reads"] += 1
    return answers


def stress(stats):
    rng = Random(101348)
    # Row zero collides in every permutation in the first round. The
    # other rows spread over the unoccupied bins in some permutation.
    forced = []
    for j in range(5):
        same = [0]+list(range(1+3*j, 4+3*j))
        order = same[:]
        for i in range(1, 16):
            if i not in same:
                start = 16+3*((len(order)-4)//4)
                order += [i, start, start+1, start+2]
        forced.append(order+list(range(52, 64)))
    route(64, [(i, k) for i in range(16) for k in range(4)],
          rng, 2, 5, stats, forced)
    route(256, [(0, k) for k in range(16)], rng, 2, 10, stats)
    for m in (2, 4, 8, 16, 32, 64, 128):
        for trial in range(12):
            u = 1 << rng.randrange(m.bit_length())
            requests = [(rng.randrange(m//u), rng.randrange(u)) for _ in range(m)]
            if trial % 3 == 0:
                requests = [(i, k) for i in range(m//u) for k in range(u)]
            if trial % 3 == 1:
                requests = [(rng.randrange(m), rng.randrange(m)) for _ in range(m)]
            # Different sparse words, possibly negative shifts, and large
            # cancelling terms represented here by arbitrary Python integers.
            center = 1 << (m+2)
            lengths = [4*center+i for i in range(m)]
            rows = [(7*center+rng.randrange(center), 5*center) for i in range(m)]
            shifts = [(3*center, 2*center+rng.randrange(2*center)) for k in range(m)]
            def letter(i, pos):
                return T(pos) ^ int((pos % (i+2)) == 0)
            got = check_tables(m, requests, lengths, rows, shifts, letter,
                               rng, 256 if trial % 2 else 4, stats)
            assert got == [letter(i, rows[i][0]-rows[i][1]+shifts[k][0]-shifts[k][1])
                           for i, k in requests]
    for n in (1, 4, 7, 31, 63, 129):
        val, _, indices = make_rows(n, rng)
        m = 1 << (max(n, len(indices))-1).bit_length()
        rows = [(val[a], val[b]) for a, b in indices]
        requests = [(rng.randrange(len(rows)), rng.randrange(n)) for _ in range(m)]
        rows += [(0, 0)]*(m-len(rows))
        values = []
        for t in range(5):
            shifts = [(t << i, 0) for i in range(m)]
            values.append(check_tables(m, requests, [1 << (n+4)]*m,
                                       rows, shifts, lambda i, pos: T(pos),
                                       rng, 256, stats))
        assert [read(bits) for bits in zip(*values)] == [
            ((rows[i][0]-rows[i][1]) >> k) & 1 for i, k in requests]
        stats["dynamic digits"] += len(requests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    # Raising the sampler's numerical bound to 256 and bounding e by 4.
    assert 4**8 * 256 * 4 * 2**64 < 8**32
    sys.setrecursionlimit(30000)
    results = Counter()
    literal_reads(results)
    stress(results)
    for key in ("later rounds", "rejected row bins", "rejected column bins",
                "duplicate requests", "unused cells"):
        assert results[key]
    print(dict(results))
