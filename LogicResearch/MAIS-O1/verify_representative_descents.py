"""Exact compressed-name representative checks. Run python -B."""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from random import Random

from verify_pooled_path_checks import bands, advice, descent
from verify_first_difference_bands import Grammar, formulas

stats = Counter()
rng = Random(19725)


def check(g, jobs, cap):
    plan = bands(g, cap, 3)
    groups = defaultdict(list)
    pairs = [advice(g, pair, plan, groups) for pair in jobs]
    choices = {key: formulas(g.word[key[0]], g.left(key[0]), g.word[key[1]], offsets, stats)
               for key, offsets in groups.items()}
    # Exercise all possible first-round stops, not just one sample.
    reps = {}
    for i, (d, tape) in enumerate(pairs):
        events = [ev for *_, ev in tape if ev]
        for j, (key, side, off) in enumerate(events):
            split, corr = choices[key][off]
            ident = (key, split, corr)
            t = reps.setdefault(ident, (i, j))
            rep, designated = t
            rd, rtape = pairs[rep]
            later = [ev for *_, ev in rtape if ev]
            rk, _, roff = later[designated]
            assert rk == key and choices[rk][roff] == (split, corr)
            stop = {later[designated+1][0]} if designated+1 < len(later) else set()
            assert rk not in stop
            rep_answer = descent(g, jobs[rep], rtape, stop, choices)
            assert rd == rep_answer
            # Obtain the designated origins separately, charging no
            # wide class correction on either of these two reads.
            table = {key: {off: (split, 0), roff: (split, 0)}}
            base = descent(g, jobs[i], tape, {key}, table)
            prior = descent(g, jobs[rep], rtape, {key}, table)
            assert base + rep_answer - prior == d
            assert d-base == corr
            stats['identities'] += 1
            stats['shared pair'] += rep != i
            stats['different origins'] += base != prior
            stats['second stop'] += bool(stop)
            stats['terminal'] += not stop


def test():
    g = Grammar()
    a, b = 0, 1
    pairs = []
    pref = 0
    for j in range(14):
        z = g.join(a, a)
        a, b = g.join(a, b), g.join(b, a)
        # Discrepancy after a long common prefix and optional shifts.
        for x in (0, 1, pref, z):
            pairs.append((g.join(x, g.join(a, a)), g.join(x, g.join(a, b))))
            pairs.append((g.join(x, g.join(b, b)), g.join(x, g.join(b, a))))
        pref = g.join(pref, 1)
    for cap in (5, 9, 13, 21, 33):
        check(g, pairs, cap)
    # A repeated last-letter discrepancy supplies many consecutive
    # light opportunities on shared rules with different starting offsets.
    g = Grammar()
    a, b = 0, 1
    pairs = []
    prefix = 0
    for j in range(15):
        a, b = g.join(a, a), g.join(a, b)
        if j in (6, 12, 14):
            pairs += [(g.join(0, a), g.join(0, b)),
                      (g.join(prefix, a), g.join(prefix, b))]
        prefix = g.join(0, prefix)
    for cap in (2, 3, 4, 6):
        check(g, pairs, cap)
    # Fixed-width chunks and a possibly overlapping last term.
    for H in range(1, 9):
        for t in range(H+1, 44*H+2):
            exps = list(range(0, t, H))+[t]
            terms = [rng.randrange(-(1 << (16*H)), 1 << (16*H)) for e in exps]
            value = 0
            for sign in (-1, 1):
                for k in range(20):
                    field = 0
                    for j in range(k, len(exps)-1, 20):
                        item = max(0, sign*terms[j]) << exps[j]
                        assert not field & item
                        field |= item
                    value += sign*field
            assert value+(terms[-1] << t) == sum(x << e for x, e in zip(terms, exps))
            stats['shifted sums'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    assert 1+Q(605,1000)*(Q(2803,1000)-Q(3,2)) < Q(179,100)
    test()
    print(dict(stats))
    assert all(stats[name] for name in ('shared pair', 'different origins', 'second stop', 'terminal'))
