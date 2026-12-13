"""Exact multilevel identity tests for GEOMETRIC-REPRESENTATIVES.md."""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from random import Random

from verify_pooled_path_checks import bands, advice, descent
from verify_first_difference_bands import Grammar, formulas

rng = Random(750913)
stats = Counter()


def test_table(g, jobs, cap, budget, thin):
    plan = bands(g, cap, budget)
    groups = defaultdict(list)
    pairs = [advice(g, pair, plan, groups) for pair in jobs]
    corrections = {key: formulas(g.word[key[0]], g.left(key[0]), g.word[key[1]],
                                 offsets, stats)
                   for key, offsets in groups.items()}
    events = [[ev for *_, ev in tape if ev] for _, tape in pairs]
    # Vary small finite samples to exercise long chains. No asymptotic
    # hitting-set assertion is made for these deliberately tiny cases.
    current = dict.fromkeys(range(len(jobs)), -1)
    records = {}
    depth = 0
    while current:
        after = {}
        selected = {k for k in groups if rng.randrange(thin) == 0}
        for i, incoming in current.items():
            outgoing = next((j for j in range(incoming+1, len(events[i]))
                             if events[i][j][0] in selected), None)
            if outgoing is None:
                records[depth, i] = incoming, None, None
                continue
            key, _, off = events[i][outgoing]
            split, corr = corrections[key][off]
            ident = key, split, corr
            rep, designated = after.setdefault(ident, (i, outgoing))
            assert incoming < outgoing
            records[depth, i] = incoming, outgoing, rep
            stats["different user"] += i != rep
            stats["self pointer"] += i == rep
            stats["split capture"] += split
            stats["later capture"] += not split
        current = dict(after.values())
        assert len(after) == len(current)
        depth += 1
        assert depth <= len(plan)+1

    def base(i, j):
        key, _, off = events[i][j]
        split, _ = corrections[key][off]
        # Replay this one prefix separately to test the saved origin.
        return descent(g, jobs[i], pairs[i][1], {key}, {key: {off: (split, 0)}})

    for original, (target, _) in enumerate(pairs):
        value = 0
        t, i = 0, original
        while True:
            incoming, outgoing, rep = records[t, i]
            if t:
                assert incoming >= 0
                arrival = base(i, incoming)
                stats["unequal bases"] += arrival != previous
                value -= arrival
            if outgoing is None:
                value += descent(g, jobs[i], pairs[i][1], set(), {})
                break
            previous = base(i, outgoing)
            value += previous
            assert events[i][outgoing][0] == events[rep][records[t+1, rep][0]][0]
            i, t = rep, t+1
        assert value == target
        stats["comparisons"] += 1
        stats["at least three pointers"] += t >= 3
        stats["longest chain"] = max(stats["longest chain"], t)


def run():
    p = Q(5, 8)
    assert 1+p+((1+p)*p-p)**2/(4*p*p) == Q(441, 256) < Q(7, 4)
    assert 2*p+Q(2, 5)/4+Q(3, 8)*Q(201, 200) == Q(13815, 8000) < Q(7, 4)
    assert Q(6)-Q(7, 4) == Q(17, 4)
    g = Grammar()
    a, b, pref = 0, 1, 0
    jobs = []
    for j in range(14):
        a, b = g.join(a, a), g.join(a, b)
        for prefix in (pref, 0, g.join(0, 1), 1):
            jobs.append((g.join(prefix, a), g.join(prefix, b)))
        pref = g.join(pref, 1)
    for cap in (2, 3, 4, 5, 8, 11):
        for thin in (1, 2, 4):
            test_table(g, jobs, cap, 3, thin)
    # Overlapping long zeros and displaced first differences, with
    # the right-hand word reaching the same band from another origin.
    g = Grammar()
    z = 0
    for j in range(12):
        z = g.join(z, z)
    x = g.join(z, g.join(z, 1))
    y = g.join(z, g.join(z, 0))
    jobs = []
    for j in range(1, 80):
        left = g.parse(b"0"*j, rng)
        right = g.parse(b"0"*(j+1), rng)
        jobs.append((g.join(g.join(left, x), 0), g.join(right, y)))
    for cap in (3, 4, 6, 13):
        test_table(g, jobs, cap, 5, 1)
    # Two nodes per doubling level below the common tops keep a
    # long sequence of opportunities in light bands.
    g = Grammar()
    a, b = 0, 1
    for j in range(16):
        a, b = g.join(a, a), g.join(a, b)
    jobs = [(g.join(k, a), g.join(k, b)) for k in (0, 1)]
    for cap in (2, 3, 4):
        test_table(g, jobs, cap, 3, 1)
    # The prefix lengths differ by a small amount, with trailing
    # padding ensuring that both internal words enter the same band.
    g = Grammar()
    z = [0]
    for j in range(16):
        z.append(g.join(z[-1], z[-1]))
    x = g.join(z[11], g.join(z[12], g.join(1, z[11])))
    y = z[13]
    jobs = []
    for j in range(2, 21):
        pre = g.join(z[15], g.parse(b"0"*j, rng))
        pad = g.join(z[15], g.parse(b"0"*(j-1), rng))
        jobs.append((g.join(g.join(z[15], x), pad), g.join(g.join(pre, y), z[15])))
    assert all(len(g.word[i]) == len(g.word[j]) for i,j in jobs)
    for cap in range(3, 35):
        test_table(g, jobs, cap, 3, 1)
    assert all(stats[key] for key in ("different user", "self pointer", "unequal bases",
                                       "later capture", "split capture", "at least three pointers"))
    print("PASS", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    run()
