"""Two probes for a selected name discrepancy. Exact integer grid replay."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from random import Random

from verify_first_difference_bands import Grammar, formulas, discrepancy
from verify_pooled_path_checks import bands, advice

stats = Counter()


def check(g, jobs, cap, budget):
    m = len(g.word)
    plan = bands(g, cap, budget)
    users, groups = [], defaultdict(list)
    for pair in jobs:
        d, tape = advice(g, pair, plan, defaultdict(list))
        assert d == discrepancy(g.word[pair[0]], g.word[pair[1]])
        nodes = list(pair)
        orig = [0, 0]
        for n, (lo, hi, heavy, low) in enumerate(plan):
            S = 1 << lo
            t = max(orig)
            q = d-t
            if not heavy and q >= 2*S:
                early = int(orig[1] < orig[0])
                y = nodes[1-early]
                late = t
                while len(g.word[y]) > 32*m*q:
                    left = g.left(y)
                    go = late+left <= d
                    if go and 32*m*left >= q:
                        stats["stopped by turn"] += 1
                        break
                    stats["passed"] += 1
                    late += left if go else 0
                    y = g.children[y][go]
                assert 0 <= (late-t)*32 <= q
                stats["changed origin"] += late != t
                x, start = nodes[early], orig[early]
                while True:
                    B = start+g.left(x)
                    if late < B <= d:
                        break
                    go = B <= d
                    if go:
                        start = B
                    x = g.children[x][go]
                p = 1 << ((d-late).bit_length()-1)
                assert S <= p < (1 << hi)
                assert (p < len(g.word[y]) <= 128*m*p or
                        p <= 32*m*g.left(y) < 64*m*p)
                key = (x, y, p, 4*(B-late)//p)
                groups[key].append(late-B)
                users.append((pair, d, tape, n, early, key, late-B, late, B))
            else:
                assert q//S < 2
                stats["one bit"] += 1
            for side in range(2):
                node = nodes[side]
                while len(g.word[node]) >= S and g.children[node]:
                    left = g.left(node)
                    go = orig[side]+left <= d
                    if go:
                        orig[side] += left
                    node = g.children[node][go]
                nodes[side] = node

    classes = {k: formulas(g.word[k[0]], g.left(k[0]), g.word[k[1]], choices, stats)
               for k, choices in groups.items()}
    for pair, d, tape, n, early, key, off, late, B in users:
        nodes, turns = list(pair), [set(), set()]
        previous = None
        p = (m+1).bit_length()+7
        for j, (lo, low, digit, moves, _) in enumerate(tape[:n+1]):
            if low != previous:
                exact = [g.position(v) for v in turns]
                approx = [((v-exact[1]) << p) >> low for v in exact]
                previous = low
                stats["restarts"] += 1
            scale = 1 << (lo+p-low)
            start = max(approx)

            def walk(side, probe, end, turn):
                while nodes[side] != end:
                    node = nodes[side]
                    step = (g.left(node) << p) >> low
                    stats["rounded"] += step << low != g.left(node) << p
                    assert abs(approx[side]+step-probe) >= scale//16
                    go = approx[side]+step <= probe
                    if go:
                        approx[side] += step
                        turns[side].add(node)
                    nodes[side] = g.children[node][go]
                if turn is not None:
                    if turn:
                        approx[side] += (g.left(end) << p) >> low
                        turns[side].add(end)
                    nodes[side] = g.children[end][turn]

            if j < n:
                for side, move in enumerate(moves):
                    if move is not None:
                        last, turn, shift = move
                        walk(side, start+digit*scale+shift*scale//4, last, turn)
            else:
                x, y, power, _ = key
                half = (power << p) >> (low+1)
                walk(1-early, approx[1-early]+half, y, None)
                walk(early, approx[1-early]+half, x, True)
        assert g.position(turns[1-early]) == late
        assert g.position(turns[early]) == B
        split, corr = classes[key][off]
        assert d == g.position(turns[early if split else 1-early])+corr
        stats["double stops"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    p = Q(633, 1000)
    assert 1+p+p*p/4 < Q(867, 500)
    assert 2*p+Q(3, 10)*Q(266, 1000)+Q(367, 1000)*Q(201, 200) < Q(867, 500)
    g = Grammar()
    zs = [0]
    for _ in range(22):
        zs.append(g.join(zs[-1], zs[-1]))
    a = g.join(zs[11], g.join(0, zs[22]))
    b = g.join(zs[11], g.join(1, zs[22]))
    check(g, [(g.join(a, 0), g.join(0, b))], 64, 10)
    rng = Random(40105)
    for _ in range(10):
        g = Grammar()
        a, b = 0, 1
        jobs = []
        for h in range(15):
            z = g.join(a, a)
            a, b = z, g.join(a, b)
            if h > 1 and (h % 4 == 2 or h == 14):
                for _ in range(3):
                    k = rng.randrange(2, 20)
                    prefix = g.parse(b"0"*k, rng)
                    jobs.append((g.join(prefix, a), g.join(prefix, b)))
        for cap in (4, 8, 13, 21, 41):
            check(g, jobs, cap, 3)
    assert all(stats[k] for k in ("rounded", "double stops", "passed",
                                  "changed origin", "stopped by turn"))
    print("PASS", dict(stats))
