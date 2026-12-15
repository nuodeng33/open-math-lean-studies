"""Independent symbolic check of the two finite tables in tables.txt.

Use reciprocal multipliers and Leibniz determinants over Q[lambda,t].
No interpolation, Hessenberg recurrence, matrix powers or imported checks.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("This check requires assertions.")


def det(rows):
    """Group Leibniz terms by the set of columns used in the first i rows.

    An entry is a list of (lambda exponent, t exponent, coefficient) terms.
    """
    data = {0: {(0, 0): Q(1)}}
    for row in rows:
        out = defaultdict(lambda: defaultdict(int))
        for mask, poly in data.items():
            for j, terms in enumerate(row):
                bit = 1 << j
                if not terms or mask & bit:
                    continue
                sign = (-1) ** bin(mask >> j).count("1")
                new = out[mask | bit]
                for a, b, c in terms:
                    for (k, l), x in poly.items():
                        new[k+a, l+b] += sign*c*x
        data = out
    return {key: v for key, v in data[(1 << len(rows))-1].items() if v}


def pencil(h, anchored):
    # h is the reciprocal of P or g, truncated modulo z^m.
    # In ordinary differentiation the final row is evaluation at 1.
    m = len(h)
    n = m if anchored else m+1
    rows = [[[] for _ in range(n)] for _ in range(n)]
    for i in range(m):
        for j in range(i+1):
            rows[i][j] = [(1, k, c) for k, c in h[i-j].items()]
        if i+1 < n:
            rows[i][i+1].append((0, 0, -i-1))
        if anchored:
            rows[i][i].append((0, 0, -i-1))
    if not anchored:
        rows[m] = [[(1, 0, 1), (0, 1, -j)] for j in range(n)]
    return rows


def solve(m, anchored):
    n = m if anchored else m+1
    h = [{0: Q(1)}] + [{} for _ in range(m-1)]
    target = {(n, 0): 1}
    if anchored:
        target.update({(n-j, j): (-1)**j * comb(n, j) for j in range(1, n)})
        target[0, 0] = (-1)**n * factorial(n)
    for j in range(1, m):
        base = det(pencil(h, anchored))
        h[j] = {0: Q(1)}
        shifted = det(pencil(h, anchored))
        keys = {k for k in base.keys() | shifted.keys() | target.keys() if k[0] == n-j}
        pivot = {b: shifted.get((a, b), 0) - base.get((a, b), 0) for a, b in keys}
        assert {b: v for b, v in pivot.items() if v} == {0: factorial(j)*comb(m, j+1)}
        h[j] = {b: Q(target.get((a, b), 0) - base.get((a, b), 0), pivot[0])
                for a, b in keys if target.get((a, b), 0) != base.get((a, b), 0)}
    rows = pencil(h, anchored)
    char = det(rows)
    if anchored:
        assert char == target
        # [s] det(lambda h(J)-E+s(I+J)) at lambda=t.
        result = defaultdict(int)
        for i in range(m):
            row = [[(0, 0, 1)] if i-j in (0, 1) else [] for j in range(m)]
            for (a, b), c in det(rows[:i]+[row]+rows[i+1:]).items():
                result[a+b] += c
        assert all(j < n or c == 0 for j, c in result.items())
        return [result[j] for j in range(n)]
    assert {k: v for k, v in char.items() if k[0] != 1} == target
    assert all(b <= m for a, b in char)
    return [(-1)**m * char.get((1, b), 0) for b in range(m+1)]


def check():
    tables = Path(__file__).with_name("tables.txt").read_text("utf8")
    for m in range(2, 11):
        R = solve(m, False)
        q = [sum(R[k+1:]) for k in range(m)]
        assert sum(R) == 0 and all(x*q[0] > 0 for x in q)
        line, = (s for s in tables.splitlines() if s.startswith(f"|{m}|"))
        _, _, scale, entries, _ = line.split("|")
        assert q == [Q(scale)*int(x) for x in entries.split(",")]
    print("PASS: all nine derivative sign polynomials, coefficient by coefficient.")
    T = solve(11, True)
    assert "\n".join(map(str, T)) in tables.replace("\r", "")
    f = factorial(11)
    lo = Q("4.9092387795843953590346026372626798769623")
    hi = lo + Q(1, 10**40)
    assert lo**11 < f < hi**11
    lower = sum(min(x*lo**j, x*hi**j) for j, x in enumerate(T))/f
    upper = sum(max(x*lo**j, x*hi**j) for j, x in enumerate(T))/f
    assert Q(-16645745541, 10**20) < lower <= upper < Q(-16645745540, 10**20)
    print("PASS: all eleven trace coefficients and -16645745541 < 10^20 U < -16645745540.")


if __name__ == "__main__":
    check()
