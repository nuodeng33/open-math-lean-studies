"""Independent integer enumeration of exact-degree-32 operand histories.

The model records the natural degrees of the two inputs at each gate,
ordered within each pair. The standard library suffices on Python 3.10+.
"""

from __future__ import annotations

import argparse
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
import re
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
Pair = tuple[int, int]
History = tuple[Pair, ...]
DOUBLES = tuple((2**i, 2**i) for i in range(5))
DELAY_BOUND = (25, 25, 28, 31, 32, 32)


class Result(NamedTuple):
    kind: str
    after: int | None
    extra: Pair | None
    status: str
    bound: int


def monomials(degrees: tuple[int, ...] = (0, 1), history: History = ()):
    """Enumerate all monomial runs that retain X^32 in their final state."""
    if 32 in degrees:
        yield history
    if len(history) == 6:
        return
    for a, b in combinations_with_replacement(degrees, 2):
        following = tuple(sorted(set(degrees) | {a+b}))
        if following[-1] * 2**(5-len(history)) >= 32:
            yield from monomials(following, history + ((a, b),))


def strict_price(history: History) -> int:
    """Charge missing coefficients directly, with the two manuscript refinements."""
    pivots = [0, 1]
    price = 8
    for a, b in history:
        if a+b <= pivots[-1] or a > b or a not in pivots or b not in pivots:
            raise ValueError(f"not a strict history: {history}")
        raw = pivots.index(a) + pivots.index(b) - 2
        terms = [a+d for d in pivots if 0 < d < b] + [b+d for d in pivots if 0 < d < a]
        gaps = len(set(range(max(terms, default=0) + 1)).difference(pivots))
        if pivots == [0, 1, 2, 4, 6] and a == b == 6:
            price += 1 + len(set(range(9)).difference(pivots))
        else:
            price += min(raw, gaps)
        pivots.append(a+b)
    if history[:3] == DOUBLES[:3]:
        levels = {d: 1 for d in (0, 1, 2, 4, 8)}
        for a, b in history[3:]:
            levels[a+b] = sum(max(levels[d] for d in levels if d <= x) for x in (a, b))
        if max(levels.values()) <= 4:
            price = min(price, 32)
    return price


def classify(h: History) -> Result:
    if h == DOUBLES:
        return Result("five", None, None, "-", 25)
    peak = 1
    for j, (a, b) in enumerate(h):
        if peak < a+b <= 32:
            peak = a+b
            continue
        if h[:j] + h[j+1:] != DOUBLES:
            raise ValueError(f"unexpected prefix or suffix: {h}")
        if a == 0:
            return Result("constant", j, (a, b), "old", 25)
        if a+b > 32:
            return Result("overshoot", j, (a, b), "new", 25)
        if a == b:
            return Result("duplicate", j, (a, b), "old" if a == 1 else "both",
                          DELAY_BOUND[a.bit_length()])
        i = b.bit_length() - 1
        moved = DOUBLES[:i] + ((a, b),) + DOUBLES[i:]
        return Result("unequal", j, (a, b), "new", min(DELAY_BOUND[j], strict_price(moved)))
    return Result("strict", None, None, "-", strict_price(h))


def format_pair(pair: Pair) -> str:
    return f"{pair[0]}*{pair[1]}"


def factors(before: set[int], degree: int):
    """Sparse integer polynomials in a monomial prefix, including the zero polynomial."""
    if degree == 0:
        return [{}, {0: 1}, {0: -1}]
    return [{degree: 1}] + [{degree: 1, i: c} for i in sorted(before)
                            if i < degree for c in (-1, 1)]


def probe_insertions(found: list[tuple[History, Result]]) -> int:
    checked = 0
    for h, r in found:
        if r.after is None:
            continue
        j, (a, b) = r.after, r.extra
        before = {0, 1, *(x+y for x, y in h[:j])}
        flags = set()
        for f, g in product(factors(before, a), factors(before, b)):
            if not (f.keys() <= before and g.keys() <= before and
                    (max(f, default=0), max(g, default=0)) == (a, b)):
                raise ValueError((h, f, g))
            z = Counter()
            for i, x in f.items():
                for k, y in g.items():
                    z[i+k] += x*y
            support = {i for i, value in z.items() if value}
            flags.add("old" if support <= before else "new")
            checked += 1
        expected = {"old", "new"} if r.status == "both" else {r.status}
        if flags != expected:
            raise ValueError((h, flags, expected))
    return checked


def entries() -> list[tuple[History, Result]]:
    # Full paths first, without using the decomposition to generate them.
    found = [(h, classify(h)) for h in monomials()]
    found.sort(key=lambda item: (item[1].after is not None, item[1].after or 0,
                                 item[1].extra or (), len(item[0]), item[0]))
    kinds = Counter(r.kind for _, r in found)
    bounds = Counter(r.bound for _, r in found)
    if len(set(h for h, _ in found)) != len(found) or kinds != {
            "five": 1, "strict": 20, "constant": 27, "duplicate": 15,
            "unequal": 20, "overshoot": 6}:
        raise ValueError(kinds)
    if bounds != {25: 39, 28: 10, 30: 10, 31: 10, 32: 17, 33: 3}:
        raise ValueError(bounds)
    slots = [DOUBLES[:j] + (pair,) + DOUBLES[j:] for j in range(6)
             for pair in combinations_with_replacement((0, *(2**i for i in range(j+1))), 2)]
    if len(slots) != 83 or len(set(slots)) != 78 or not set(slots) <= dict(found).keys():
        raise ValueError("insertion mismatch")
    probe_insertions(found)
    return found


def render(rows: list[tuple[History, Result]]) -> str:
    lines = ["row\tgates\tkind\tafter_doublings\textra_pair\tproduct\tbound\thistory"]
    for i, (h, row) in enumerate(rows, 1):
        after = str(row.after) if row.after is not None else "-"
        pair = format_pair(row.extra) if row.extra else "-"
        lines.append("\t".join((str(i), str(len(h)), row.kind, after, pair, row.status,
                                str(row.bound), ",".join(map(format_pair, h)))))
    return "\n".join(lines) + "\n"


def parse(raw: str) -> History:
    if not re.fullmatch(r"\d+\*\d+(,\d+\*\d+)*", raw):
        raise argparse.ArgumentTypeError("use a comma-separated sequence such as 1*1,2*2")
    return tuple(tuple(sorted(map(int, item.split("*")))) for item in raw.split(","))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--tsv", action="store_true", help="print the recomputed full table")
    group.add_argument("--lookup", type=parse, help="lookup after ordering each pair")
    args = parser.parse_args()
    rows = entries()
    data = render(rows)
    if args.tsv:
        print(data, end="")
        return
    if data != (HERE / "HISTORIES.tsv").read_text(encoding="utf-8"):
        raise ValueError("stored history table differs")
    if args.lookup:
        print(dict(rows).get(args.lookup, "absent"))
        return
    print("Histories", len(rows))
    print("Kinds", dict(Counter(r.kind for _, r in rows)))
    print("Sparse factor tests", probe_insertions(rows))
    print("Extra products", dict(Counter(r.status for _, r in rows if r.extra)))
    print("Parameter bounds", dict(sorted(Counter(r.bound for _, r in rows).items())))


if __name__ == "__main__":
    main()
