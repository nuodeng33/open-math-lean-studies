"""Independent integer evaluation of the seven-product central rows.

The input is read directly from the Lean literals. Every linear and quadratic
coordinate is a separate Python integer. No packed-word operations, floating
point interval bounds, or proposed intermediate values are used.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent / "Lean/JetWords/Slim"
N = 74
SCALE = 1 << 128
LIMIT = 1 << 144
WIDTH = 2107
DIMENSION = N * N + WIDTH
ROWS = 36


def require(ok, description):
    if not ok:
        raise ValueError(description)


def integers(text):
    return list(map(int, re.findall(r"-?\d+", text)))


def read_graph():
    data = (ROOT / "Graph.lean").read_text(encoding="utf-8")
    pattern = r"def sevenCubeOps : Array GraphOp := #\[([^]]*)\]"
    steps = [line.strip() for line in re.search(pattern, data).group(1).split(",") if line.strip()]
    ops = []
    for i, expr in enumerate(steps):
        kind, *args = expr.replace("(", "").replace(")", "").split()
        require(kind in {".add", ".sub", ".mul", ".const", ".input"}, expr)
        values = tuple(map(int, args))
        require(len(args) == (1 if kind == ".input" else 2), expr)
        if kind == ".input":
            require(0 <= values[0] < 75, expr)
        elif kind == ".const":
            require(values[1] > 0, expr)
        else:
            require(all(0 <= k < i for k in values), expr)
        ops.append((kind, values))
    ends = integers(re.search(r"def sevenCubeEnds : Array Nat := #\[([^]]*)\]", data).group(1))
    require(len(ops) == WIDTH and len(ends) == ROWS + 1 and all(0 <= x < WIDTH for x in ends),
            "operations and end rows")
    return ops, ends


def read_case(number):
    data = (ROOT / f"V{number:02}/Data.lean").read_text(encoding="utf-8")
    require("def m : Layout := ⟨74,2107⟩" in data, "dimensions")
    inputs = re.findall(r"^def input(\d+) : Input := (.+)$", data, re.M)
    matrix = re.findall(r"^def matrix(\d+) : Array ℤ := (.+)$", data, re.M)
    require([int(t) for t, _ in inputs] == list(range(75)), "inputs")
    require([int(t) for t, _ in matrix] == list(range(ROWS)), "matrix indices")
    values = [integers(x) for _, x in inputs]
    weights = [integers(x) for _, x in matrix]
    require(all(len(t) == N + 1 for t in values), "input dimension")
    require(all(len(t) == ROWS for t in weights), "row width")
    xs = data.split("def xs : Array Input := #[", 1)[1].split("]", 1)[0]
    require(xs.split() == [f"input{k}," for k in range(74)] + ["input74"], "input order")
    test = data.split("def d : Test :=", 1)[1]
    head, rest = test.split("],", 1)
    require(head.strip().startswith("⟨36,0,#[") and integers(head) == [36, 0, *range(36)], "row order")
    den, ranges = rest.split(",", 1)
    denominator = int(den)
    radii = [(int(a), int(b)) for a, b in re.findall(r"⟨(\d+),(\d+)⟩", ranges)]
    require(denominator > 0 and len(radii) == ROWS and "], true⟩" in ranges, "test parameters")
    return values, weights, denominator, radii


def least_margin(case, ops, ends):
    import numpy as np

    xs, matrix, den, radii = case
    use = Counter(ends)
    for op, args in ops:
        if op not in {".input", ".const"}:
            use.update(args)
    table = {}
    for i, (op, args) in enumerate(ops):
        if op in {".input", ".const"}:
            if op == ".input":
                center, *row = xs[args[0]]
            else:
                center = args[0] * SCALE // args[1]
                row = [0] * N
            linear = np.array(row, dtype=object)
            quadratic = np.zeros(DIMENSION, dtype=object)
            quadratic[N * N + i] = N + 1
        else:
            a, x, q, lx, hx = table[args[0]]
            b, y, r, ly, hy = table[args[1]]
            if op == ".mul":
                center = a * b // SCALE
                linear = (x * b + y * a) >> 128
                mixed = np.outer(x, y)
                quadratic = 2 * (q * b + r * a)
                quadratic[:N * N] += (mixed + mixed.T).reshape(-1)
                quadratic >>= 129
                quadratic[N * N + i] += (lx * hy + ly * hx + hx * hy) // SCALE + N + DIMENSION + 2
            elif op == ".add":
                center, linear, quadratic = a + b, x + y, q + r
            else:
                center, linear, quadratic = a - b, x - y, q - r
            for k in args:
                use[k] -= 1
                if not use[k]:
                    del table[k]
        l1 = sum(abs(linear))
        l2 = sum(abs(quadratic))
        require(abs(center) + l1 + l2 <= LIMIT, f"intermediate bound at {i}")
        if use[i]:
            table[i] = center, linear, quadratic, l1, l2

    c, _, _, l1, l2 = table[ends[-1]]
    margin = c - l1 - l2
    require(margin > 0, "signed guard")
    ratios = []
    for i, ((num, div), weights) in enumerate(zip(radii, matrix, strict=True)):
        c = 0
        x = np.zeros(N, dtype=object)
        q = np.zeros(DIMENSION, dtype=object)
        for w, node in zip(weights, ends[:-1], strict=True):
            center, linear, quadratic, _, _ = table[node]
            c += w * center
            x += w * linear
            q += w * quadratic
        bound = num * den * SCALE
        require(num > 0 and div > 0 and
                div * sum(map(abs, weights)) * LIMIT + bound < (1 << 432), f"row guard {i}")
        x *= div
        x[i] -= bound
        upper = abs(div * c) + sum(abs(x)) + div * sum(abs(q))
        require(upper < bound, f"row {i}")
        ratios.append(Fraction(upper, bound))
    return max(ratios), Fraction(margin, SCALE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", type=int, nargs="+", choices=range(1, 11))
    args = parser.parse_args()
    ops, ends = read_graph()
    for case in args.cases:
        ratio, margin = least_margin(read_case(case), ops, ends)
        print(f"Case {case:02}: 2107 operations, 36 rows, maximum ratio {ratio}, "
              f"positive guard margin {margin}", flush=True)


if __name__ == "__main__":
    main()
