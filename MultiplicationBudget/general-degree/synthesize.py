"""Find and prove exact MF-25 algebraic degrees without an input table.

Python 3.9+. A nonmatching search reports an open interval and stops.
All tests are one-sided unless the two certificates meet.
"""

from collections import defaultdict
from functools import lru_cache
from sys import argv

import bellman as dp


@lru_cache(None)
def prefixes(Q, allowance):
    """Unmerge all predecessor paths that might attain the state."""
    if len(Q) == 1:
        return ((),)
    if allowance < 0 or any(d > 2**i for i, d in enumerate(reversed(Q))):
        return ()
    out = []
    for w in Q[:-1]:
        D = tuple(d for d in Q if d != w)
        for a, b, z, h in dp.children(D, 0, allowance, need=w):
            for v in prefixes(D, allowance - h):
                out.append(v + ((a, b, z),))
    return tuple(out)


def histories(terminal):
    m, r, _, path = terminal
    Q = tuple(sorted([1] + [z for a, b, z in path[:-1]], reverse=True))
    K = m * m + 1 - r - sum(d > r for d in Q)
    edge = path[-1]
    price = next(e for a, b, z, e in dp.children(Q, 0, K) if (a, b, z) == edge)
    for v in prefixes(Q, K - price):
        yield v + (edge,)


def root_gap(path, r):
    """A missing X^-1 coefficient after extracting a power root."""
    D = {1}
    for i, (a, b, h) in enumerate(path):
        e = max(D)
        if h == 2 * e and e >= 3 and e - 1 not in D and r > h and r % h == 0:
            w = {d: 1 for d in D | {h}}
            for u, v, z in path[i + 1 :]:
                # Echelonize only against pivots above the new label.
                cost = max(w[d] for d in w if d <= u) + max(w[d] for d in w if d <= v)
                w[z] = max([cost] + [w[d] for d in w if z < d <= u + v])
            if max(w[d] for d in w if d <= r) <= r // h:
                return h
        D.add(h)
    return None


def direct(path):
    """Match each requested label, including every cancellation."""
    W = {1: None}
    for a, b, z in path:
        t = a + b
        if t in W:
            if W[t] != (a, b):
                return False
            t = max(
                a + max([0] + [d for d in W if d < b]),
                b + max([0] + [d for d in W if d < a]),
            )
            W[z] = None
        else:
            W[z] = (a, b)
        if t != z:
            return False
    return True


def prove_table(last=11, prime=127, cutoff=45000, show=False):
    if last < 1:
        raise ValueError("positive budget required")
    cap = {m: min(2**m, m * m + 1) for m in range(1, last + 1)}
    if prime <= cap[last]:
        raise ValueError("choose a larger supported prime")
    active = set(cap)
    hits = {}
    # Descend by one unit of allowed loss at a time. Each call considers
    # every degree at or above its threshold, even with higher pivots.
    for loss in range(cap[last]):
        goals = {m: cap[m] - loss for m in sorted(active)}
        if not goals:
            break
        if min(goals.values()) < 3 and loss > 0:
            break
        terminals = defaultdict(list)
        for row in dp.scan(goals, cutoff, verbose=False):
            m, r, _, _ = row
            terminals[m, r].append(row)
        for m, r in sorted(terminals):
            if r != goals[m]:
                # Pruning can vary with threshold. Only the fresh level
                # is needed, the preceding iterations checked larger r.
                continue
            paths = [path for row in terminals[m, r] for path in histories(row)]
            eligible = [path for path in paths if root_gap(path, r) is None]
            if not eligible:
                continue
            good = []
            for path in eligible:
                if not direct(path):
                    continue
                word = tuple((a, b) for a, b, _ in path)
                d, rank, _cols = dp.chart(word, p=prime)
                if d == r and rank == r + 1:
                    good.append(path)
            print(
                m,
                r,
                "terminal",
                len(terminals[m, r]),
                "paths",
                len(paths),
                "pass residue",
                len(eligible),
                "certified",
                len(good),
                flush=True,
            )
            if show or not good:
                for path in eligible:
                    print("rank proved" if path in good else "unresolved", path)
            if not good:
                print("No matching certificate. No conclusion of equality at", m, r)
                return None
            hits[m] = (r, good)
            active.remove(m)
        prefixes.cache_clear()
    if active:
        print("Incomplete search", sorted(active))
        return None
    values = [hits[m][0] for m in sorted(hits)]
    if values != sorted(set(values)):
        raise ArithmeticError("check all shorter programs separately")
    print("PASS: recovered algebraic maxima", values)
    return hits


if __name__ == "__main__":
    dp.JUMP = "--jump" in argv
    args = [int(v) for v in argv[1:] if v not in ("--jump", "--show")]
    if prove_table(*args, show="--show" in argv) is None:
        raise SystemExit(1)
