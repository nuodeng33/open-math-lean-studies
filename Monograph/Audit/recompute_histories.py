"""Check the degree-32 strict table and delayed labels by independent enumeration.

Default dependencies are Python 3.10+ and Git. The optional comparison with
the original research program needs NumPy and the unchanged local classify.py.
The finite check deals with labels and parameter counts. Validity of polynomial
covers for real programs, including cancellation, is a separate Lean proof.
"""

import argparse
import ast
from collections import Counter
import hashlib
from itertools import combinations_with_replacement
import json
from pathlib import Path
import re
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[2]
RESEARCH = "084c682fdabdd61b3dacb44b6bfecb195a22f322"
FROZEN = "1751021eb809241104698ed18dc1e690f37560d5"
DIRECTORY = "MultiplicationBudget/degree32"
INPUTS = {
    "classification.md": "04ae55fa06e8282ea41bad359e6d5d19c25dffc5f5b427806c0dbc58fdb109be",
    "classify.py": "871e3cd4698e562333f2fd056369e21518185a353b1ea1b51fe3f05dbe696fe4",
}
DOUBLES = tuple((i, i) for i in (1, 2, 4, 8, 16))
STEM = DOUBLES[:3] + ((4, 8),)
SURVIVORS = (STEM + ((4, 12), (16, 16)), STEM + ((8, 12), (12, 20)),
             STEM + ((12, 12), (8, 24)))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git_bytes(commit, path):
    return subprocess.check_output(["git", "-C", str(ROOT), "show", f"{commit}:{path}"])


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(obj):
    return sha(json.dumps(obj, separators=(",", ":")).encode())


def validate_inputs():
    for name, expected in INPUTS.items():
        for commit in (RESEARCH, FROZEN):
            data = git_bytes(commit, f"{DIRECTORY}/{name}")
            require(sha(data) == expected, f"unexpected {name} at {commit}")


def strict(degrees=(0, 1), history=()):
    """Grow every strictly increasing schedule, testing the target only at the end."""
    if len(history) == 6:
        if degrees[-1] == 32:
            yield history
        return
    for a, b in combinations_with_replacement(degrees[1:], 2):
        if a+b > degrees[-1]:
            yield from strict(degrees + (a+b,), history + ((a, b),))


def charge(degrees, a, b):
    """List all allowed cross terms and bound their free monomial positions."""
    lower_a = [d for d in degrees if 0 < d < a]
    lower_b = [d for d in degrees if 0 < d < b]
    variation = [d+b for d in lower_a] + [a+d for d in lower_b]
    gaps = set(range(1 + max(variation, default=-1))) - set(degrees)
    cost = min(len(variation), len(gaps))
    if degrees == (0, 1, 2, 4, 6) and a == b == 6:
        cost = min(cost, 1 + len(set(range(9)) - set(degrees)))
    return cost


def costs(history, degrees=(0, 1)):
    result = []
    for a, b in history:
        require(a in degrees and b in degrees and 0 < a <= b and a+b > degrees[-1],
                "invalid increasing step")
        result.append(charge(degrees, a, b))
        degrees += (a+b,)
    return result + [len(degrees)]


def price(history):
    n = sum(costs(history))
    if history[:3] == DOUBLES[:3]:
        levels = {d: 1 for d in (0, 1, 2, 4, 8)}
        for a, b in history[3:]:
            levels[a+b] = sum(max(r for d, r in levels.items() if d <= h) for h in (a, b))
        if max(levels.values()) <= 4:
            n = min(n, 9+23)
    return n


def ledger(table, witness):
    raw = table.split("def table :", 1)[1].split(":=", 1)[1].split("set_option", 1)[0]
    parsed = [(tuple(row), k) for row, k in ast.literal_eval(raw.strip())]
    labels = re.findall(r"^  \| \.\w+ => (\[\(.*\)\])$", table, re.M)
    main = tuple(tuple(ast.literal_eval(row)) for row in labels)
    prices = re.findall(r"map delayPrice = (\[[\d,]+\])", witness)
    require(len(prices) == 1, "missing duplicate costs")
    return parsed, main, ast.literal_eval(prices[0])


def delayed(rows):
    """Enumerate low products at all chronological slots after pure doublings."""
    moved, duplicates, unequal = set(), set(), set()
    for j in range(1, 6):
        peak = 2**j
        for a, b in combinations_with_replacement([2**k for k in range(j+1)], 2):
            if a+b > peak:
                continue
            k = b.bit_length()-1
            # For an equal pair, move the product just after its first copy.
            slot = k + int(a == b)
            target = DOUBLES[:slot] + ((a, b),) + DOUBLES[slot:]
            original = DOUBLES[:j] + ((a, b),) + DOUBLES[j:]
            require(Counter(original) == Counter(target), "changed pair multiset")
            if a == b:
                duplicates.add(original)
            else:
                unequal.add(original)
                require(target in rows and rows[target] < 33, "unexpected unequal label")
                moved.add(target)
    require((len(duplicates), len(unequal), len(moved)) == (15, 20, 10), "delayed counts")
    print("delayed duplicates", len(duplicates), "unequal", len(unequal), "moved rows", len(moved))


def compare_reference(rows):
    path = ROOT / DIRECTORY / "classify.py"
    require(sha(path.read_bytes().replace(b"\r\n", b"\n")) == INPUTS[path.name],
            "local reference differs")
    ref = runpy.run_path(str(path))
    other = []
    for degrees, pairs, _, _ in ref["strict_shapes"]():
        history = tuple((degrees[i], degrees[j]) for i, j in pairs)
        other.append((history, ref["strict_bound"](degrees, pairs)))
    require(other == rows, "reference strict bounds")
    original = [ref["duplicate_bound"](row[3]) for row in ref["double_shapes"]()]
    require(original == [25, 29, 31, 32, 32], "reference duplicate bounds")
    print("reference agrees on strict labels and bounds, reference duplicate bounds", original)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-reference", action="store_true")
    args = parser.parse_args()
    validate_inputs()
    rows = [(h, price(h)) for h in strict()]
    require(len(rows) == len(dict(rows)) == 20, "strict row count")
    require(tuple(h for h, k in rows if k >= 33) == SURVIVORS, "principal labels")
    # Only seven gaps remain up to degree 12 after extending the quartic span.
    fourth = costs(DOUBLES[2:], (0, 1, 2, 3, 4))
    require(fourth == [3, 7, 10, 8], "quartic continuation")
    duplicate = [sum(costs(DOUBLES)), sum(fourth), 1+2+2+8+10+8, 9+23, 9+23]
    require(duplicate == [25, 28, 31, 32, 32], "duplicate bounds")
    delayed(dict(rows))
    counts = sorted(Counter(k for _, k in rows).items())
    print("strict (bound, count)", counts, "table SHA-256", digest(rows))
    print("duplicate bounds", duplicate, "quartic continuation", fourth)
    src = [git_bytes(FROZEN, f"Monograph/Histories/{name}.lean").decode()
           for name in ("Catalogue", "Witness")]
    require(ledger(*src) == (rows, SURVIVORS, duplicate), "Lean ledger differs")
    print("Lean ledger agrees with all strict rows, principal labels and duplicate bounds")
    if args.compare_reference:
        compare_reference(rows)


if __name__ == "__main__":
    main()
