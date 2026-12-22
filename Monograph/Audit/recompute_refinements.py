"""Recompute both 33-coordinate certificates independently from pinned Git objects.

Run with Python 3.10+ from any directory of a checkout containing the two commits.
This uses only the standard library and Git. It does not import the original
interval verifiers or parse previously generated audit logs.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RESEARCH = "084c682fdabdd61b3dacb44b6bfecb195a22f322"
REFINEMENTS = "ec2b79305a88ce294d54c2a4b65ef7644dc6ebdd"
S = 1 << 80
ZERO = (0, 0)
ONE = (S, S)
Interval = tuple[int, int]
HEADS = [[1, 1], [2, 2], [3, 3], [3, 4], [4, 5], [5, 6]]


@dataclass(frozen=True)
class Example:
    name: str
    sha256: str
    module: str
    table: str
    fixed: tuple[int, int]
    radius: int
    eta: int
    paper_norm: int
    paper_lip: Fraction


CASES = (
    Example(
        "degree31_boundary",
        "432e1419aa2f55c6073af22cc7e0312a64894570cb6b32b5eaf3ab07cbdf7654",
        "Boundary", "Degree31BoundaryData", (1, 20), S >> 23, S >> 38,
        10815, Fraction(1, 2),
    ),
    Example(
        "cubic",
        "5903361171e0b8beca4cd9925d7736dcd1d4bad32ee6a36630ca6055a00ce6f8",
        "Sparse", "Degree32CubicData", (1, 13), 3 * (S >> 19), S >> 26,
        190, Fraction(48, 100),
    ),
)


def require(condition, label):
    if not condition:
        raise ValueError(label)


def blob(commit, name):
    return subprocess.check_output(["git", "-C", str(ROOT), "show", f"{commit}:{name}"])


def lean(name):
    return blob(REFINEMENTS, f"Monograph/{name}.lean").decode("utf-8")


def plus(a: Interval, b: Interval) -> Interval:
    return a[0] + b[0], a[1] + b[1]


def times(a: Interval, b: Interval) -> Interval:
    if a == ZERO or b == ZERO:
        return ZERO
    corners = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return min(corners) // S, (max(corners) + S - 1) // S


def magnitude(a):
    return max(abs(a[0]), abs(a[1]))


@dataclass(frozen=True)
class Jet:
    value: Interval
    slopes: tuple[Interval, ...]

    def __add__(self, other):
        pairs = zip(self.slopes, other.slopes, strict=True)
        return Jet(plus(self.value, other.value), tuple(plus(a, b) for a, b in pairs))

    def __mul__(self, other):
        pairs = zip(self.slopes, other.slopes, strict=True)
        d = tuple(plus(times(a, other.value), times(self.value, b)) for a, b in pairs)
        return Jet(times(self.value, other.value), d)


@dataclass(frozen=True)
class Poly:
    coefficients: tuple[Jet, ...]

    def __add__(self, other):
        a, b = self.coefficients, other.coefficients
        n = min(len(a), len(b))
        return Poly(tuple(a[i] + b[i] for i in range(n)) + a[n:] + b[n:])

    def __mul__(self, other):
        a, b = self.coefficients, other.coefficients
        zero = Jet(ZERO, (ZERO,) * len(a[0].slopes))
        c = [zero] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                c[i+j] = c[i+j] + u * v
        return Poly(tuple(c))


def circuit(center, columns, radius):
    """Follow Rank32.wire's product20 equations, carrying all directions at once."""
    zeros = (ZERO,) * (33 if radius else 0)
    x = Poly((Jet(ZERO, zeros), Jet(ONE, zeros)))
    p = []
    for k, t in enumerate(center):
        r = radius if k in columns else 0
        d = tuple(ONE if columns[j] == k else ZERO for j in range(len(zeros)))
        p.append(Poly((Jet((t - r, t + r), d),)))
    a = x*x
    b = (a+p[0]*x)*(a+p[1]*x)
    c = (b+p[2]*x+p[3]*a)*(b+p[4]*x+p[5]*a)
    d = (b+p[6]*x+p[7]*a)*(c+p[8]*x+p[9]*a+p[10]*b)
    e = (c+p[11]*x+p[12]*a+p[13]*b)*(d+p[14]*x+p[15]*a+p[16]*b+p[17]*c)
    f = (d+p[18]*x+p[19]*a+p[20]*b+p[21]*c)*(e+p[22]*x+p[23]*a+p[24]*b+p[25]*c+p[26]*d)
    require([len(u.coefficients)-1 for u in (a,b,c,d,e,f)] == [2,4,8,12,20,32], "degrees")
    return (p[27]+p[28]*x+p[29]*a+p[30]*b+p[31]*c+p[32]*d+p[33]*e+p[34]*f).coefficients


def determinant(rows):
    """Exact Bareiss elimination, independent of the modular rank test."""
    a = [row[:] for row in rows]
    sign = divisor = 1
    for k in range(len(a)-1):
        pivot = next((j for j in range(k, len(a)) if a[j][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            sign = -sign
            a[k], a[pivot] = a[pivot], a[k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                v = a[k][k]*a[i][j] - a[i][k]*a[k][j]
                a[i][j], rem = divmod(v, divisor)
                require(rem == 0, "Bareiss division")
        divisor = a[k][k]
    return sign*a[-1][-1]


def dot(row, vector):
    z = ZERO
    for k, v in zip(row, vector, strict=True):
        z = plus(z, times((k, k), v))
    return z


def row_bounds(matrix, values, box, target):
    residual = [plus(v.value, (-y, -y)) for v, y in zip(values, target, strict=True)]
    err = [magnitude(dot(row, residual)) for row in matrix]
    norm = [sum(map(abs, row)) for row in matrix]
    lip = []
    for i, row in enumerate(matrix):
        total = 0
        for j in range(33):
            lo, hi = dot(row, (v.slopes[j] for v in box))
            identity = ONE if i == j else ZERO
            total += magnitude(plus(identity, (-hi, -lo)))
        lip.append(total)
    return err, norm, lip


def exactly_one(text, pattern):
    matches = re.findall(pattern, text, re.M)
    require(len(matches) == 1, f"expected one match for {pattern}")
    return matches[0]


def compare_tables(case, data, values, box):
    text = lean(f"Legacy4371/MatrixCertificates/{case.table}")
    center, slots, radius = exactly_one(text, r"^def box : Box := ⟨!\[(.*?)\], !\[(.*?)\],(\d+)⟩$")
    require(list(map(int, center.split(","))) == data["center"], "center")
    columns = data["columns"]
    expected = [f"some {columns.index(i)}" if i in columns else "none" for i in range(35)]
    require(slots.split(",") == expected and int(radius) == case.radius, "slots or radius")
    sparse = case.module == "Sparse"
    eta = str(case.eta) if sparse else "2^42"
    require(exactly_one(text, r"^def eta : ℤ := (.*)$") == eta, "target radius")
    if sparse:
        require(int(exactly_one(text, r"^def κ : ℤ := (-?\d+)$")) == data["target"][3], "κ")
    else:
        require("def target (i : Fin 33) : ℤ := if i.val = 31 ∨ i.val = 32 then scale else 0"
                in text, "boundary target")

    def vector(k):
        raw = exactly_one(text, rf"^def {k} : Fin 33 → ℤ := !\[(.*)\]$")
        return list(map(int, raw.split(",")))

    def matrix(k):
        raw = exactly_one(text, rf"^def {k} : Fin 33 → Fin 33 → ℤ := !\[(.*)\]$")
        rows = raw.split(",")
        require(rows == [f"{k}{i}" for i in range(33)], f"{k} row order")
        return [vector(a) for a in rows]

    lo, hi = ("fcl", "fch") if sparse else ("lo", "hi")
    require(f"def fc (i : Fin 33) : I := ⟨{lo} i,{hi} i⟩" in text, "fc")
    require("def ji (i j : Fin 33) : I := ⟨jl i j,jh i j⟩" in text, "ji")
    require([j.value for j in values] == list(zip(vector(lo), vector(hi), strict=True)), "fc table")
    require(matrix("r") == data["inverse"], "preconditioner")
    for name, end in [("jl", 0), ("jh", 1)]:
        require(matrix(name) == [[d[end] for d in v.slopes] for v in box], f"{name} table")


def compare_refinements(case, e, n, l, move, maximizing_row):
    module = f"Refinements/{case.module}"
    text = lean(module)
    sparse = case.module == "Sparse"
    target = "targetRaw κ" if sparse else "target"
    for key, value in dict(d="box", target=target, r="r", fc="fc", ji="ji", eta="eta",
                           error=e, op=n, lip=l, move=move).items():
        require(exactly_one(text, rf"^  {key} := (.*)$") == str(value), f"data.{key}")
    require(f"⟨{maximizing_row},by decide +kernel⟩" in text, "attained row")
    for pattern in (r"row(\d+)", r"column(\d+)" if sparse else r"cell(\d+)\.1"):
        indices = re.findall(r"^\s*· exact " + pattern + "$", text, re.M)
        require(list(map(int, indices)) == list(range(33)), "row or column coverage")
    for group in range(4):
        body = lean(f"{module}{group}")
        rows = re.findall(r"^theorem row(\d+) :\n(.*?) := by decide \+kernel", body, re.M | re.S)
        require([int(i) for i, _ in rows] == list(range(group, 33, 4)), "row grouping")
        for i, statement in rows:
            expected = f"""rowBound (errI (fun k j => I.point (r k j)) ji {i}) ≤ {l} ∧
              (dotI (fun j => I.point (r {i} j)) (fun j => fc j + -(I.point ({target} j)))).bound ≤ {e} ∧
              rowBound (fun j => I.point (r {i} j)) ≤ {n}"""
            require(statement.split() == expected.split(), f"{module} row {i}")


def check(case):
    path = f"MultiplicationBudget/degree32/{case.name}/certificate.json"
    raw = blob(RESEARCH, path)
    require(hashlib.sha256(raw).hexdigest() == case.sha256, "certificate SHA-256")
    require(blob(REFINEMENTS, path) == raw, "certificate changed")
    data = json.loads(raw)
    require(data["shape"] == "product20" and data["degree"] == 32, "chart")
    require(data["bits"] == 80 and data["scale"] == S and data["left_right"] == HEADS, "scale or heads")
    require(data["sourceRadius"] == case.radius and data["targetRadius"] == case.eta, "radii")
    cols = [k for k in range(35) if k not in case.fixed]
    require(data["columns"] == cols and len(data["center"]) == 35, "active weights")
    target = [0]*33
    target[32] = S
    if case.module == "Sparse":
        target[3] = -788978928213 * (S >> 46)
    else:
        target[31] = S
    require(data["target"] == target, "target")
    b = data["inverse"]
    require(len(b) == 33 and all(len(row) == 33 for row in b), "matrix shape")
    for row in [data["columns"], data["center"], data["target"], *b]:
        require(all(type(x) is int for x in row), "non-integer data")
    residue = determinant(b) % 101
    require(residue != 0, "singular reduction modulo 101")
    center = circuit(data["center"], cols, 0)
    box = circuit(data["center"], cols, case.radius)
    compare_tables(case, data, center, box)
    bounds = row_bounds(b, center, box, target)
    e, n, l = map(max, bounds)
    r, eta = case.radius, case.eta
    move = e + (n*eta+S-1)//S + (l*r+S-1)//S
    require(e*S + n*eta + l*r <= move*S < r*S, "invariance")
    require(l < S*case.paper_lip and n < S*case.paper_norm, "paper bounds")
    slack = r - e - case.paper_norm*eta - case.paper_lip*r
    require(slack > 0, "rounded paper constants")
    maxima = [row.index(max(row)) for row in bounds]
    compare_refinements(case, e, n, l, move, maxima[1])
    digest = hashlib.sha256(json.dumps(bounds, separators=(",", ":")).encode()).hexdigest()
    print(case.name, "certificate", case.sha256)
    print("  det mod 101 =", residue, "maximizing rows (E, N, L) =", maxima)
    print("  E =", e, "N =", n, "L =", l)
    print("  move =", move, "room =", r-move, "paper room (units of 1/S) =", slack)
    print("  row SHA-256 =", digest)


if __name__ == "__main__":
    for example in CASES:
        check(example)
    print("Both certificates, interval tables, bound rows and aggregation indices agree.")
