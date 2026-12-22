"""Recheck the 16 by 16 coefficient derivative and the anchor identities.

Uses only Python 3.10+ and Git. Coefficients are stored in ascending order.
No evaluation Vandermonde, modular inverse, or numerical determinant is used.
"""

from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
RESEARCH = "084c682fdabdd61b3dacb44b6bfecb195a22f322"
FROZEN = "1751021eb809241104698ed18dc1e690f37560d5"
MANUSCRIPT = "MultiplicationBudget/degree30/manuscript.tex"
DIGEST = "d39714c6fa57a4dc9b186f4ea0ef09c668d3826b269658ca7db86075720d4d67"


def require(condition, label):
    if not condition:
        raise ValueError(label)


def add(*ps):
    c = [0] * max(map(len, ps))
    for p in ps:
        for j, v in enumerate(p):
            c[j] += v
    return c


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def scale(k, a):
    return [k*x for x in a]


def shift(a, k):
    return [0]*k + a


def chart(c, d, b, e):
    return add(mul(d, add(mul(c, add(d, b)), e)), [256])


def determinant(matrix):
    a = [list(map(Fraction, row)) for row in matrix]
    value = Fraction(1)
    for k in range(len(a)):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            value = -value
        value *= a[k][k]
        for i in range(k+1, len(a)):
            q = a[i][k]/a[k][k]
            a[i] = [x - q*y for x, y in zip(a[i], a[k], strict=True)]
    return value


def lean_text(module):
    path = f"{FROZEN}:Monograph/EvenAnchor/{module}.lean"
    return subprocess.check_output(["git", "-C", str(ROOT), "show", path]).decode()


def read_factor(text, symbol):
    begin = text.split(f"private def {symbol} : M := ![", 1)[1]
    data = begin.split("]]", 1)[0] + "]"
    rows = [list(map(Fraction, row.split(","))) for row in re.findall(r"!\[([^]]+)\]", data)]
    require(len(rows) == 16 and all(len(row) == 16 for row in rows), "factor dimensions")
    return rows


def check_tables(formulas, matrix, det):
    entries = lean_text("Entries")
    for index, q in enumerate(formulas):
        body = entries.split(f"def q{index} ", 1)[1].split("lemma", 1)[0]
        terms = re.findall(r"\(if k = (\d+) then (-?\d+) else 0\)", body)
        require([(int(i), int(v)) for i, v in terms] == [(i, v) for i, v in enumerate(q) if v],
                f"integer coefficients of q{index}")
    text = lean_text("Determinant")
    swaps = re.findall(r"Equiv\.swap (\d+) (\d+)", text.split("private lemma", 1)[0])
    require(len(swaps) == 8, "number of swaps")
    grid = range(16)
    order = list(grid)
    for x, y in swaps:
        a, b = int(x), int(y)
        require(0 <= a < 16 and 0 <= b < 16 and a != b, "invalid transposition")
        order[a], order[b] = order[b], order[a]
    require(sum(x > y for j, y in enumerate(order) for x in order[:j]) % 2 == 0,
            "permutation sign")
    lo, hi = read_factor(text, "l0"), read_factor(text, "u0")
    require(all(lo[i][i] == 1 for i in grid), "lower diagonal")
    require(all(lo[i][j] == hi[j][i] == 0 for j in grid for i in range(j)),
            "triangular factors")
    for i in grid:
        for j in grid:
            value = sum(lo[i][r]*hi[r][j] for r in grid)
            require(value == matrix[order[i]][j], f"rational factorization at {i},{j}")
    require(math.prod(hi[i][i] for i in grid) == det, "triangular determinant")
    print("Even row permutation", order)
    print("All four integer polynomials and 256 rational products agree")


def main():
    for commit in (RESEARCH, FROZEN):
        text = subprocess.check_output(["git", "-C", str(ROOT), "show", f"{commit}:{MANUSCRIPT}"])
        require(hashlib.sha256(text).hexdigest() == DIGEST, "manuscript changed")
    h = [2, 2, 1]
    c = mul(h, h)
    d = mul([-4, 0, 0, 0, 1], [2, -2, 1])
    b = [0, 0, 0]
    e = scale(32, h)
    require(add(mul(c, d), e) == mul(add([16], shift([1], 8)), h), "CD+E")
    require(chart(c, d, b, e) == shift([1], 16), "anchor")

    # Independently compare the manuscript columns with centered differences.
    # Every individual univariate parameter has degree at most two in G.
    columns = []
    sizes = (4, 6, 3, 3)
    formulas = (mul(d, d), add(scale(2, mul(c, d)), e), mul(c, d), d)
    for index, size in enumerate(sizes):
        for k in range(size):
            inc = [c, d, b, e]
            dec = [c, d, b, e]
            inc[index] = add(inc[index], shift([1], k))
            dec[index] = add(dec[index], shift([-1], k))
            twice = add(chart(*inc), scale(-1, chart(*dec)))
            formula = shift(formulas[index], k)
            column = formula + [0] * (16-len(formula))
            require(len(column) == 16 and twice == scale(2, column) + [0], (index, k))
            columns.append(column)
    matrix = list(zip(*columns, strict=True))
    det = determinant(matrix)
    require(det == -(1 << 46), "integer determinant")
    require(det % 101 == 19, "residue")
    check_tables(formulas, matrix, det)
    print("C =", c, "D =", d, "B =", b, "E =", e)
    print("16 coefficient columns agree, including the zero leading variation")
    print("determinant =", det, "residue modulo 101 =", det % 101)
    data = json.dumps(matrix, separators=(",", ":")).encode()
    print("matrix SHA-256 =", hashlib.sha256(data).hexdigest())


if __name__ == "__main__":
    main()
