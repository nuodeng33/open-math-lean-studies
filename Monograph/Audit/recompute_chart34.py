"""Independent audit of the earlier 34-weight chart and its sampled matrices.

Python 3.10+ and Git suffice. The exact computation uses scalar evaluations
over the integers, interpolation and fraction-free determinants. The optional
--compare-reference checks both unchanged original research scripts.
"""

import argparse
from hashlib import sha256
import json
from math import comb, factorial, lcm, prod
from pathlib import Path
from random import Random
import re
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[2]
RESEARCH = "084c682fdabdd61b3dacb44b6bfecb195a22f322"
FROZEN = "1751021eb809241104698ed18dc1e690f37560d5"
INPUTS = {
    "MultiplicationBudget/README.md": "45026114ddab4828187bb4646d89a28c6956101a5de06c5f2361eab2114906cd",
    "MultiplicationBudget/jacobian32.py": "bf372faf745a82349dec76d33b19d92177e7fbca75da6f93a895e1f60aba5f3d",
    "MultiplicationBudget/sample_check.py": "8e8b7d2314b45744603c178e764895503a28d200bc560f5f2620dc578193513f",
    "MatrixFormal/MatrixCertificates/MultiplicationRank.lean":
        "1cd5ab15916a87925f867885be869445a5bdf44100891141660f781578e84011",
    "MatrixFormal/MatrixCertificates/MultiplicationChart.lean":
        "03c52b1cece1f6375fc6a5a22fc63d203df601e8393d07557fe7e39a77504667",
}
MOD = 101
GRID = range(33)
ACTIVE = [i for i in range(34) if i != 29]
STAGES = ((2, 2), (3, 3), (4, 3), (5, 4), (6, 5))


def require(test, text):
    if not test:
        raise ValueError(text)


def git_bytes(commit, path):
    return subprocess.check_output(["git", "-C", str(ROOT), "show", f"{commit}:{path}"])


def digest(obj):
    return sha256(json.dumps(obj, separators=(",", ":")).encode()).hexdigest()


def coordinates(point):
    """Determine the full-chart permutation from the order of the factor heads."""
    result = []
    cursor = 0
    for stage, pair in enumerate(STAGES):
        groups = []
        for side, head in enumerate(pair):
            if stage == 0 and side == 1:
                groups.append(["0"])
            else:
                groups.append([f"p {j}" for j in range(cursor, cursor+head-1)])
                cursor += head-1
        for k in sorted((0, 1), key=lambda k: pair[k]):
            result.extend(groups[k])
    require(cursor == 26, "factor count")
    result.extend(f"p {i}" for i in range(cursor, 34))
    lean = git_bytes(FROZEN, "Monograph/Extensions/Chart34.lean").decode()
    vector = lean.split("def embed34 ", 1)[1].split("![", 1)[1].split("]", 1)[0]
    require([p.strip() for p in vector.split(",")] == result, "chart embedding")
    model = git_bytes(RESEARCH, "MatrixFormal/MatrixCertificates/MultiplicationChart.lean").decode()
    initial = model.split("def point ", 1)[1].split("![", 1)[1].split("]", 1)[0]
    require([int(p) for p in initial.split(",")] == point, "origin")


def value(weights, x):
    """Evaluate the six products with unbounded integers, in the original order."""
    registers = [1, x, x*x]
    cursor = 0
    for stage, heads in enumerate(STAGES):
        factors = []
        for side, head in enumerate(heads):
            f = registers[head]
            if stage != 0 or side != 1:
                for r in registers[1:head]:
                    f += weights[cursor]*r
                    cursor += 1
            factors.append(f)
        registers.append(prod(factors))
    require(cursor == 26, "coefficient order")
    return sum(v*w for v, w in zip(registers, weights[cursor:], strict=True))


def sample(point):
    """Lagrange differentiation at 0, using 0,...,32 as parameter shifts.

    Each parameter is at first linear, and every subsequent multiplication
    at most doubles its degree. Hence 32 is an upper bound.
    """
    scale = lcm(*range(1, 33))
    terms = [(-1)**(k+1) * comb(32, k) * (scale//k) for k in range(1, 33)]
    result = []
    for x in GRID:
        base = value(point, x)
        row = []
        for j in range(34):
            w = point.copy()
            s = 0
            for k, multiplier in enumerate(terms, 1):
                w[j] = point[j]+k
                s += multiplier*(value(w, x)-base)
            derivative, rem = divmod(s, scale)
            require(rem == 0, "nonintegral derivative")
            row.append(derivative)
        result.append(row)
    return result


def interpolate(column):
    """Recover coefficients of the polynomial in X from evaluation derivatives."""
    out = [0]*33
    factor = [1]
    for j in GRID:
        coeff, rem = divmod(column[0], factorial(j))
        require(rem == 0, "nonintegral falling-factorial coefficient")
        for i, t in enumerate(factor):
            out[i] += coeff*t
        factor = [a-j*b for a, b in zip([0]+factor, factor+[0], strict=True)]
        column = [b-a for a, b in zip(column, column[1:])]
    return out


def determinant(matrix):
    """Exact determinant by Bareiss elimination with pivoting."""
    a = list(map(list, matrix))
    sign = divisor = 1
    for i in range(32):
        r = next(k for k in range(i, 33) if a[k][i])
        if r != i:
            a[i], a[r] = a[r], a[i]
            sign = -sign
        for k in range(i+1, 33):
            for j in range(i+1, 33):
                num = a[k][j]*a[i][i] - a[k][i]*a[i][j]
                a[k][j], rem = divmod(num, divisor)
                require(rem == 0, "inexact elimination")
        divisor = a[i][i]
    return sign*a[32][32]


def rank_table(text, tag):
    regex = rf"^private def {tag}(\d+) : Fin 33 → F := !(\[[\d,]+\])$"
    rows = re.findall(regex, text, re.M)
    require([int(i) for i, _ in rows] == list(GRID), f"{tag} rows")
    a = [json.loads(row) for _, row in rows]
    require(all(len(row) == 33 and all(0 <= x < MOD for x in row) for row in a), "dimensions")
    return a


def check_tables(samples):
    old = git_bytes(RESEARCH, "MatrixFormal/MatrixCertificates/MultiplicationRank.lean").decode()
    new = git_bytes(FROZEN, "Monograph/Extensions/MultiplicationRank.lean").decode()
    require(rank_table(old, "a") == samples == rank_table(new, "a"), "sample entries")
    inverse = rank_table(old, "b")
    require(rank_table(new, "b") == inverse, "inverse entries")
    for left, right in ((samples, inverse), (inverse, samples)):
        for i in GRID:
            for j in GRID:
                entry = sum(left[i][k]*right[k][j] for k in GRID) % MOD
                require(entry == int(i == j), f"inverse product {i},{j}")
    print("Both Lean tables agree, two-sided inverse verified")
    return inverse


def compare_reference(point, full, samples, inverse):
    def load(name):
        path = "MultiplicationBudget/" + name + ".py"
        src = (ROOT/path).read_bytes().replace(b"\r\n", b"\n")
        require(sha256(src).hexdigest() == INPUTS[path], f"modified local {path}")
        return runpy.run_path(str(ROOT/path))

    ref = load("jacobian32")
    expected = [ref["jac_column"](point, i)[1] for i in range(34)]
    reduced = [[v % MOD for v in row] for row in full]
    require([list(row) for row in zip(*expected)] == reduced, "original Jacobian")
    require(ref["pivots"](reduced) == (ACTIVE, 53), "original selected columns")
    other = load("sample_check")
    require(list(other["POINT"]) == point and list(other["COLUMNS"]) == ACTIVE, "reference point")
    require(other["matrix"]() == samples, "original sample matrix")
    require(other["inverse"](samples) == (inverse, 66), "original inverse")
    print("Original Python Jacobian, sample and inverse agree entry by entry")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-reference", action="store_true")
    args = parser.parse_args()
    for name, expected in INPUTS.items():
        for commit in (RESEARCH, FROZEN):
            require(sha256(git_bytes(commit, name)).hexdigest() == expected, f"{name} at {commit}")
    rng = Random(33)
    point = [rng.randrange(1, 9) for _ in range(34)]
    coordinates(point)
    tests = sample(point)
    columns = [interpolate(col) for col in zip(*tests, strict=True)]
    full = list(zip(*columns, strict=True))
    for x, row in enumerate(tests):
        for i, entry in enumerate(row):
            require(sum(c*x**k for k, c in enumerate(columns[i])) == entry, "interpolation")
    active = [[row[j] for j in ACTIVE] for row in full]
    selected = [[row[j] for j in ACTIVE] for row in tests]
    coeff_det = determinant(active)
    sample_det = determinant(selected)
    vandermonde = prod(j-i for j in GRID for i in range(j))
    require(vandermonde*coeff_det == sample_det, "integer determinant identity")
    residues = tuple(x % MOD for x in (coeff_det, sample_det, vandermonde))
    require(residues == (53, 66, 87), "determinant residues")
    print("weights", point)
    print("coefficient, sample, Vandermonde determinants modulo 101", residues)
    print("integer coefficient matrix SHA-256", digest(active))
    print("integer sample matrix SHA-256", digest(selected))
    samples = [[v % MOD for v in row] for row in selected]
    inverse = check_tables(samples)
    if args.compare_reference:
        compare_reference(point, full, samples, inverse)


if __name__ == "__main__":
    main()
