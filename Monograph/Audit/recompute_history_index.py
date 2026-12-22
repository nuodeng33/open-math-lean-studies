"""Bound the possible history labels by exploring pivot sets with cancellation.

The independent upper enumeration never assumes five pure doublings or a
particular insertion pattern. Explicit monomial witnesses and a single extra
binomial for some duplicate steps supply the lower check. Requires Git,
Python 3.10+ and the adjacent independent recompute_histories.py.
"""

from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations_with_replacement
from pathlib import Path
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[2]
FROZEN = "a62d646c636a1032738ddc2856bcfc2044733435"


def require(test, reason):
    if not test:
        raise ValueError(reason)


def pivot_search():
    """Overestimate possible leading degrees of the current linear span.

    If the new leading degree exists, subtract its pivot and continue reducing.
    The result is zero or has one missing lower pivot. Allow ANY such lower
    pivot, without assuming that this particular cancellation is realizable.
    A constant factor always leaves the span unchanged.
    """
    choices = defaultdict(set)
    counts = Counter()
    final = Counter()

    def grow(degrees, history, flags):
        n = len(history)
        counts[n] += 1
        if 32 in degrees:
            choices[history].add(flags)
            final[n] += 1
        if n == 6:
            return
        for a, b in combinations_with_replacement(sorted(degrees), 2):
            head = a+b
            if max(head, max(degrees)) * 2**(5-n) < 32:
                continue
            if a == 0:
                pivots = [None]
            elif head not in degrees:
                pivots = [head]
            else:
                pivots = [None] + sorted(set(range(head))-degrees)
            for d in pivots:
                new = degrees if d is None else degrees | {d}
                grow(new, history + ((a, b),), flags + (d is not None,))

    grow({0, 1}, (), ())
    print("visited levels", [counts[k] for k in range(7)], "terminal occurrences", dict(final))
    return choices


def witnesses(h):
    """Construct independent witnesses in spans of monomials.

    Try the two given monomials at every gate. Also try replacing exactly
    one y^b by y^b+y with b>1 when y^(a+b) is already available. Then a
    fresh y^(a+1) is obtained by subtracting that old leading monomial.
    """
    flags = set()
    for trial in range(-1, len(h)):
        available = {0, 1}
        trace = []
        for i, (a, b) in enumerate(h):
            if a not in available or b not in available:
                break
            if i == trial:
                if b <= 1 or a+b not in available:
                    break
                pivot = a+1
            else:
                pivot = a+b
            trace.append(pivot not in available)
            available.add(pivot)
        else:
            if 32 in available:
                flags.add(tuple(trace))
    return flags


def history_data(paths):
    p = Path(__file__).with_name("recompute_histories.py")
    helper_sha = sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    require(helper_sha == "00dbcc914a11582634ddd076838b99cfb27b40cdac97031d5f852d40554bff1f",
            "independent strict-price helper changed")
    helper = runpy.run_path(str(p))
    helper["validate_inputs"]()
    doubles = helper["DOUBLES"]
    base_price = sum(helper["costs"](doubles))
    fourth = sum(helper["costs"](doubles[2:], (0, 1, 2, 3, 4)))
    repeated = (base_price, base_price, fourth, 1+2+2+8+10+8, 9+23, 9+23)
    require(repeated == (25, 25, 28, 31, 32, 32), "repeated degree bounds")
    strict = {h: helper["price"](h) for h in helper["strict"]()}
    require(len(paths) == 89 and all(flags == witnesses(h) for h, flags in paths.items()),
            "witness set does not attain the pivot overestimate")
    records = [(doubles, "five", "-", "-", "-", 25)]
    records.extend((h, "strict", "-", "-", "-", k) for h, k in strict.items())
    placements = []
    dropped = Counter()
    for j in range(6):
        values = (0,) + tuple(2**k for k in range(j+1))
        for a, b in combinations_with_replacement(values, 2):
            h = doubles[:j] + ((a, b),) + doubles[j:]
            placements.append(h)
            if j < 5 and a+b > 2**j:
                if a == b:
                    require(h == doubles[:j+1] + ((a, b),) + doubles[j+1:], "adjacent copy")
                    dropped["duplicate"] += 1
                else:
                    require(strict[h] < 33, "strict overlap")
                    dropped["strict"] += 1
                continue
            flags = {trace[j] for trace in paths[h]}
            status = "both" if len(flags) == 2 else ("new" if True in flags else "old")
            if a == 0:
                kind, price = "constant", 25
            elif a+b > 32:
                kind, price = "overshoot", 25
            elif a == b:
                kind, price = "duplicate", repeated[a.bit_length()]
            else:
                kind = "unequal"
                slot = b.bit_length()-1
                moved = doubles[:slot] + ((a, b),) + doubles[slot:]
                require(strict[moved] <= repeated[j], "chronological bound improves a moved cost")
                price = strict[moved]
            records.append((h, kind, j, f"{a}*{b}", status, price))
    require(len(placements) == 83 and len(set(placements)) == 78, "placement count")
    require(dropped == {"duplicate": 5, "strict": 10}, "overlap count")
    require(len(records) == len(paths) and {r[0] for r in records} == set(paths), "coverage")
    return records


def table(records):
    lines = ["row\tgates\tkind\tafter_doublings\textra_pair\tproduct\tbound\thistory"]
    for i, (h, kind, position, tag, status, bound) in enumerate(records, 1):
        text = ",".join(f"{a}*{b}" for a, b in h)
        lines.append(f"{i}\t{len(h)}\t{kind}\t{position}\t{tag}\t{status}\t{bound}\t{text}")
    return ("\n".join(lines)+"\n").encode()


def main():
    paths = pivot_search()
    records = history_data(paths)
    report = table(records)
    path = FROZEN + ":Monograph/HistoryIndex/HISTORIES.tsv"
    actual = subprocess.check_output(["git", "-C", str(ROOT), "show", path])
    require(report == actual, "history ledger differs")
    print("kinds", dict(Counter(r[1] for r in records)))
    print("products", dict(Counter(r[4] for r in records if r[4] != "-")))
    print("bounds", sorted(Counter(r[5] for r in records).items()))
    print("rows", len(records), "SHA-256", sha256(report).hexdigest())


if __name__ == "__main__":
    main()
