"""Independent degree-32 Jacobian check from integer polynomial evaluations.

The default check uses Git and Python 3.10+ only. --compare-reference also
requires NumPy and an unchanged local copy of the manuscript's classify.py.
"""

import argparse
import hashlib
import json
import math
import random
import re
import runpy
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RESEARCH = "084c682fdabdd61b3dacb44b6bfecb195a22f322"
FROZEN = "60817707db85fae2ee47e4f8145973de4f710656"
DIRECTORY = "MultiplicationBudget/degree32"
INPUTS = {
    "classification.md": "04ae55fa06e8282ea41bad359e6d5d19c25dffc5f5b427806c0dbc58fdb109be",
    "classify.py": "871e3cd4698e562333f2fd056369e21518185a353b1ea1b51fe3f05dbe696fe4",
}
# Head indices in the register list starting with 1 and X.
PREFIX = ((1, 1), (2, 2), (3, 3), (3, 4))
TAILS = {16: ((3, 5), (6, 6)), 20: ((4, 5), (5, 6)), 24: ((5, 5), (4, 6))}
RESIDUES = {16: 48, 20: 30, 24: 59}
MODULUS = 101


def require(condition, label):
    if not condition:
        raise ValueError(label)


def digest(obj):
    return hashlib.sha256(json.dumps(obj, separators=(",", ":")).encode()).hexdigest()


def validate_sources():
    for name, expected in INPUTS.items():
        for commit in (RESEARCH, FROZEN):
            src = subprocess.check_output(["git", "-C", str(ROOT), "show", f"{commit}:{DIRECTORY}/{name}"])
            require(hashlib.sha256(src).hexdigest() == expected, f"{name} at {commit}")


def readout(degree, weights):
    """Six monic products followed by the linear readout, over the integers."""
    registers = [[1], [0, 1]]
    cursor = 0
    for left, right in PREFIX + TAILS[degree]:
        pair = []
        for head in (left, right):
            f = registers[head].copy()
            for lower in registers[1:head]:
                for i, value in enumerate(lower):
                    f[i] += weights[cursor] * value
                cursor += 1
            pair.append(f)
        p, q = pair
        v = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                v[i+j] += a*b
        registers.append(v)
    require([len(p)-1 for p in registers] == [0, 1, 2, 4, 8, 12, degree, 32], "register order")
    require(cursor == 27, "factor weight count")
    out = [0] * 33
    for coefficient, row in zip(weights[cursor:], registers, strict=True):
        for i, a in enumerate(row):
            out[i] += coefficient*a
    return out


def derivative_column(degree, weights, column):
    """Newton's forward formula for the derivative at zero of a polynomial in t.

    Each weight first occurs linearly, then each subsequent product at most
    doubles its degree. Degree 32 suffices for all six gates. Use one extra
    sample to check that the 33rd difference vanishes.
    """
    rows = []
    for t in range(34):
        shifted = weights.copy()
        shifted[column] += t
        rows.append(readout(degree, shifted))
    result = [0] * 33
    for j in range(1, 34):
        rows = [[b-a for a, b in zip(u, v, strict=True)] for u, v in zip(rows, rows[1:])]
        if j == 33:
            require(not any(rows[0]), "nonzero order-33 difference")
            break
        for k, value in enumerate(rows[0]):
            q, remainder = divmod(value, j)
            require(remainder == 0, "nonintegral forward difference term")
            result[k] += q if j % 2 else -q
    return result


def independent_columns(columns):
    """Greedy column selection in the given order using division-free elimination."""
    basis = {}
    selected = []
    for j, column in enumerate(columns):
        v = [x % MODULUS for x in column]
        for k, b in sorted(basis.items()):
            v = [(b[k]*x - v[k]*y) % MODULUS for x, y in zip(v, b, strict=True)]
        if any(v):
            basis[next(i for i, x in enumerate(v) if x)] = v
            selected.append(j)
    return selected


def exact_determinant(square):
    """Bareiss determinant with exact integer divisions and signed row exchanges."""
    a = [list(row) for row in square]
    n = len(a)
    sign = previous = 1
    for k in range(n-1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k+1, n):
            for j in range(k+1, n):
                a[i][j], rem = divmod(a[i][j]*a[k][k] - a[i][k]*a[k][j], previous)
                require(rem == 0, "non-exact Bareiss division")
        previous = a[k][k]
    return sign*a[-1][-1]


def lean_text(path):
    obj = f"{FROZEN}:Monograph/{path}.lean"
    return subprocess.check_output(["git", "-C", str(ROOT), "show", obj]).decode()


def matrix_rows(src, tag):
    pattern = rf"^private def {tag}(\d+) : Fin 33 → [^:\n]+ := !(\[[0-9,]+\])$"
    found = re.findall(pattern, src, re.M)
    require([int(i) for i, _ in found] == list(range(33)), f"{tag} row order")
    rows = [json.loads(data) for _, data in found]
    require(all(len(row) == 33 and all(0 <= x < MODULUS for x in row) for row in rows),
            f"{tag} dimensions and residues")
    return rows


def check_samples(degree, weights, square, residue):
    """Match exact monomial columns to sampled jets and both stored factors."""
    prefix = "Legacy4371/MatrixCertificates/MultiplicationRank32"
    model = lean_text(prefix + "Model")
    origin = re.findall(r"^def origin [^=]+= *\n *!(\[[0-9,]+\])$", model, re.M)
    require(len(origin) == 1 and json.loads(origin[0]) == weights, "Lean origin")
    grid = range(33)
    samples = [[sum(square[k][j] * pow(i, k, MODULUS) for k in grid) % MODULUS
                for j in grid] for i in grid]
    target = matrix_rows(lean_text(prefix + f"Cert{degree}"), "a")
    require(samples == target, "sampled jet entries")
    factors = lean_text(f"Minors/Sample{degree}")
    lower = matrix_rows(factors, "lo")
    upper = matrix_rows(factors, "hi")
    require(all(lower[i][i] == 1 for i in grid), "nonunit diagonal in L")
    require(all(lower[i][j] == upper[j][i] == 0 for j in grid for i in range(j)),
            "triangular factors")
    product = [[sum(lower[i][k]*upper[k][j] for k in grid) % MODULUS
                for j in grid] for i in grid]
    swapped = samples.copy()
    swapped[0], swapped[32] = swapped[32], swapped[0]
    require(product == swapped, "LU does not match the permuted sampled jet")
    vandermonde = math.prod(j-i for j in grid for i in range(j)) % MODULUS
    det = -math.prod(upper[i][i] for i in grid) % MODULUS
    claimed = re.findall(r"^theorem sampled .*\.det = (\d+) := by$", factors, re.M)
    require(vandermonde == 87 and pow(vandermonde, -1, MODULUS) == 36,
            "Vandermonde determinant or inverse")
    require(claimed == [str(det)] and det == vandermonde * residue % MODULUS,
            "sample determinant")
    print("  sampled 33 x 33", digest(samples))
    print("  V det", vandermonde, "sample det", det, "all 1089 jets and LU products agree")


def check(degree, weights, reference):
    columns = [derivative_column(degree, weights, k) for k in range(35)]
    keep = independent_columns(columns)
    require(keep == [i for i in range(35) if i not in (29, 30)], "minor columns")
    full = list(zip(*columns, strict=True))
    square = [[row[j] for j in keep] for row in full]
    det = exact_determinant(square)
    residue = det % MODULUS
    require(residue == RESIDUES[degree], f"unexpected minor at degree {degree}")
    reduced = [[v % MODULUS for v in row] for row in full]
    print("fifth product degree", degree, "det mod 101", residue)
    print("  selected columns", keep)
    print("  integer 33 x 35", digest(full))
    print("  reduced 33 x 35", digest(reduced))
    print("  integer 33 x 33", digest(square))
    print("  exact determinant", det)
    check_samples(degree, weights, square, residue)
    if reference:
        original = reference["jacobian"](PREFIX + TAILS[degree], None, 1, MODULUS)
        require(original.tolist() == reduced, "reference Jacobian differs")
        require(reference["pivot_minor"](original, MODULUS) == (keep, residue), "reference minor differs")
        print("  reference agrees on all 1155 entries, column indices and determinant residue")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-reference", action="store_true")
    args = parser.parse_args()
    validate_sources()
    reference = None
    if args.compare_reference:
        p = ROOT / DIRECTORY / "classify.py"
        src = p.read_bytes().replace(b"\r\n", b"\n")
        require(hashlib.sha256(src).hexdigest() == INPUTS[p.name], "local reference differs")
        reference = runpy.run_path(str(p))
    rng = random.Random(1)
    weights = [rng.randrange(1, MODULUS) for _ in range(35)]
    print("weights", weights)
    for degree in TAILS:
        check(degree, weights, reference)


if __name__ == "__main__":
    main()
