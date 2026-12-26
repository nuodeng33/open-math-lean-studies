"""Reproduce the finite table checks in Sections 9 and 11 with the Python standard library."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PAPER = (HERE.parent / "TR19/Paper/tr19.tex").read_text(encoding="utf-8")


def require(test, message):
    if not test:
        raise SystemExit(f"Failed check for {message}")


def table():
    signs = {(i, 0): 1 for i in range(8)}
    for i in range(1, 8):
        signs[0, i] = 1
        signs[i, i] = -1
    cycles = ("123", "145", "176", "246", "257", "347", "365")
    require(r",\quad".join(cycles) in PAPER, "printed cycles")
    for word in cycles:
        for shift in range(3):
            i, j, k = map(int, word[shift:] + word[:shift])
            require((i ^ j) == k and (i, j) not in signs, word)
            signs[i, j], signs[j, i] = 1, -1
    require(len(signs) == 64, "multiplication table")
    mask = sum(1 << (8 * i + j) for (i, j), s in signs.items() if s < 0)
    require(r"\code{" + f"{mask:016x}" + "}" in PAPER, "printed mask")

    def dot(i, j, u, v):
        return signs[i, j] * signs[u, v] if (i ^ j) == (u ^ v) else 0

    for i, u, j, v in product(range(8), repeat=4):
        value = dot(i, j, u, v) + dot(u, j, i, v)
        require(value == 2 * int(i == u and j == v), (i, u, j, v))
    print(f"Octonions: {mask:016x}, all 4096 inner product identities passed.")


def formats():
    scores, strict = {}, {}
    for a, b, c in combinations_with_replacement(range(2, 9), 3):
        scores[a, b, c] = sum((i ^ j) < c for i in range(a) for j in range(b))
    for a, b, c, p in combinations_with_replacement(range(2, 9), 4):
        hist = Counter(j ^ k ^ l for j, k, l in product(range(b), range(c), range(p)))
        h = tuple(hist[i] for i in range(a))
        total = sum(h)
        up = a * scores[b, c, p]
        require(h[0] == scores[b, c, p] and total <= up, (a, b, c, p))
        scores[a, b, c, p] = total
        if total < up:
            strict[a, b, c, p] = (h, total, up)
    require(len(strict) == 10 and len(scores) == 294, "format counts")
    require(sum(len(k) == 3 for k in scores) == 84, "triple count")
    print("All 210 quadruples checked. Exactly 200 match the slicing bound.")
    return scores, strict


def compare_rows(scores, strict):
    row = re.compile(
        r"^\\\(\(([\d,]+)\)\\\)&\\\(\(([\d,]+)\)\\\)&(\d+)&(\d+)&(.+?)\\\\$",
        re.MULTILINE,
    )
    printed = {}
    intervals = set()
    for key, hist, low, high, outcome in row.findall(PAPER):
        shape = tuple(map(int, key.split(",")))
        require(shape not in printed, "distinct rows")
        printed[shape] = (tuple(map(int, hist.split(","))), int(low), int(high))
        if outcome != low:
            require(outcome == r"\([" + low + "," + high + r"]\)", shape)
            intervals.add(shape)
    require(strict == printed, "histograms, counts and slicing bounds")
    require(len(intervals) == 4, "number of intervals")
    for shape, (h, lo, hi) in sorted(printed.items()):
        label = "interval" if shape in intervals else "uses a geometric proof"
        print(f"  {shape}  H={h}  Q={lo}  aH0={hi}  {label}")

    seen = set()
    for line in (HERE / "small-table.txt").read_text(encoding="utf-8").splitlines():
        key, sep, text = line.partition("]  ")
        require(sep and key.startswith("["), "small-table format")
        dims = tuple(map(int, key[1:].split(", ")))
        require(dims in scores and dims not in seen, "non-repeated table index")
        seen.add(dims)
        if dims in intervals:
            require(text == "general certificate branch (enumeration skipped)", dims)
            continue
        q = scores[dims]
        entry = re.fullmatch(
            r"tau = 1/sqrt\((\d+)\)  coefficients \[-1, (\d+)\]  interval \[([^,]+), ([^\]]+)\]",
            text,
        )
        require(entry, dims)
        root, coeff, lo, hi = entry.groups()
        require(int(root) == int(coeff) == q, dims)
        require((Fraction(lo), Fraction(hi)) == (Fraction(1, 2 * q), Fraction(2, q)), dims)
        require(0 < Fraction(lo) < Fraction(1, q) < Fraction(hi), dims)
    require(seen == set(scores), "table coverage")
    print("All 290 direct rows match, including equations and isolating intervals.")
    print("Four interval rows remain unevaluated. Counting does not prove sharpness.")


if __name__ == "__main__":
    table()
    compare_rows(*formats())
