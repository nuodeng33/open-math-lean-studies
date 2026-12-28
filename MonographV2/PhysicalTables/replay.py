"""Exact arithmetic for both families of matrices printed in Chapter 10."""
import argparse
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
import json
from math import isqrt
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "PhysicalFive" / "Lean"
RADIAL = SOURCE / "StructureCompetition" / "Physical45"
TABLE = RADIAL / "FiveTables"
MARKS = (1008, 1085, 1549, 2022, 2399)
SCALES = (151, 473, 2293)
M = 2917
INTERVALS = [("-1/4", "-1/5"), ("-1/6", "-1/7"), ("1/4", "1/3"), ("1/2", "1"), ("1", "2")]


def require(value, label):
    if not value:
        raise ValueError(label)


def read(name, folder=RADIAL):
    return (folder / (name + ".lean")).read_text(encoding="utf8")


def numbers(text):
    return [int(x) for x in re.findall(r"\d+", text)]


def dense(text):
    terms = re.fullmatch(r"(-?\d+)\*v\^2/(\d+)([+-]\d+)\*v/(\d+)([+-]\d+)/(\d+)", text.replace(" ", ""))
    require(terms and all(int(terms[i]) % M for i in (2, 4, 6)), "quadratic denominators")
    return [Q(int(terms[i]), int(terms[i+1])) for i in (5, 3, 1)]


def row(text, name):
    return text.split("def " + name + " ", 1)[1].split(":= ", 1)[1].splitlines()[0]


def evaluate(coef, x):
    value = 0
    for c in reversed(coef):
        value = value*x + c
    return value


def fiber():
    frame, forms = read("FiveFrame"), read("FiveFactors")
    common = 187988713207952614726813518905411200
    alpha = Q(row(frame, "alpha5"))
    lam = Q(row(frame, "lambda5"))
    ell = Q(frame.split("def shared5", 1)[1].split("![", 1)[1].split(",")[7].strip())
    f, g = map(Q, re.findall(r"(?m)^  \| 36 => (\S+)$", forms))
    scaled = [c * common for c in (alpha, lam, ell, g, f-g)]
    require(all(x.denominator == 1 for x in scaled), "common denominator")
    require(common % M and alpha > 0 and 1 + 77*lam/9 > 0, "scale and pivot")
    require((9*common + 77*int(scaled[1])) % M, "fourth pivot at the prime")
    require(31**2 < 4*40*25, "positive split discriminant")
    positions = read("FivePosition")
    b = []
    for i in range(2):
        vals = [x * 1831841280000 for x in dense(row(positions, "posG" + str(i)))]
        require(all(x.denominator == 1 for x in vals), "integer affine coefficients")
        b.append([int(x) for x in vals])
    num = row(read("FiveReductionRoots"), "markNum")
    coeffs = re.findall(r"\((-?\d+)\)\*x\^(\d+)", num)
    require([int(i) for a, i in coeffs] == list(range(6)), "mark degree")
    q = [int(c) for c, i in coeffs]
    require(all(evaluate(q, Q(l))*evaluate(q, Q(r)) < 0 for l, r in INTERVALS), "real intervals")
    require(all(Q(i[1]) <= Q(j[0]) for i, j in zip(INTERVALS, INTERVALS[1:])), "disjoint interiors")
    require(q[-1] % M and b[1][-1] % M, "leading terms")
    require(tuple(x for x in range(M) if evaluate(q, x) % M == 0) == MARKS, "marks")
    require(tuple(x for x in range(M) if (common*x**3 - scaled[0]) % M == 0) == SCALES, "scales")
    require(all(evaluate(b[1], v) % M and (40*v*v-31*v+25) % M for v in MARKS), "unit divisors")
    # The cross product has degree at most seven. Eight exact evaluations determine it.
    def check(x):
        f0 = 1078*x**3/375 - 12551*x*x/322500 - 6448277*x/6450000 - Q(243518759,64500000)
        f1 = -308*x**3/75 + 52217*x*x/32250 + 670769*x/1290000 + Q(671,258)
        f2 = 22*x**3/15 - 341*x*x/300 + 11*x/12
        u, v = (evaluate(c, x) for c in b)
        return f0*v*v - f1*u*v + f2*u*u
    multiplier = check(Q(0))/q[0]
    require(multiplier and all(check(Q(x)) == multiplier*evaluate(q,x) for x in range(8)), "quintic")
    return common, [int(c) for c in scaled], b, q


def inverse(rows, cols, mod):
    require(len(rows) == len(cols) == 39 and all(len(r) == 39 for r in [*rows, *cols]), "shape")
    require(all(type(x) is int and 0 <= x < mod for r in [*rows, *cols] for x in r), "residues")
    for i, x in enumerate(rows):
        for j, y in enumerate(cols):
            require(sum(u*v for u,v in zip(x,y)) % mod == (i == j), "inverse product")


def determinant(a):
    total = 0
    for p in permutations(range(len(a))):
        t = (-1)**sum(p[i] > p[j] for i,j in combinations(range(len(a)), 2))
        for i, j in enumerate(p):
            t = t*a[i][j] % 421
        total += t
    return total % 421


def seven():
    s = read("Blocks421Data", SOURCE)
    def unpack(v):
        require(0 <= v < (1 << 351), "packed row length")
        return [(v >> (9*j)) % 512 for j in range(39)]
    def block(letter, i, j):
        pat = rf"def words{letter}{i}{j} : List ℕ :=\s*(\[[0-9,\s]+\])"
        return [unpack(n) for n in json.loads(re.search(pat, s)[1])]
    tables = []
    for i in range(3):
        c = []
        for j in range(7):
            cols = block("C", i, j)
            inverse(block("B", i, j), cols, 421)
            c.append(cols)
        rows = [[c[site][j][r] for j in (0,3,7,11,15)] for site,r in ((3,38),(4,37),(5,37),(6,37),(3,37))]
        require(determinant(rows) == 178 and determinant([r[:4] for r in rows[:4]]) == 145, "minors")
        tables.append(rows)
    require(tables[0] == tables[1] == tables[2], "scale invariant")
    source_rows = read("ExtraColumn421", SOURCE).split("Matrix.of ![", 1)[1].split("\n\ntheorem", 1)[0]
    require(numbers(source_rows) == sum(tables[0], []), "extended row table")
    return tables[0]


def matrix(text, var):
    data = text.split("def " + var + "Data : List (List K) := ", 1)[1].split("\ndef " + var + " : Matrix", 1)[0]
    return json.loads(data.strip())


@cache
def arm(a, b, side):
    text = read(f"Cache{side}{a}M{b}", TABLE)
    y, d = (json.loads(row(text, k + "Data")) for k in ("value", "derivative"))
    require(len(y) > 4 and len(d) > 4 and "12*j.val" in text and "%4096" in text, "packing")
    require(all(0 <= z < M for z in y), "arm value")
    return y, d


def entry(n):
    statement = read(f"Fast{n}Done", TABLE)
    a, p, q = map(int, re.search(r"Jmod (\d+) (\d+) (\d+)", statement).groups())
    require(f"Chapter10.FiveInverse.C{n}.A" in statement, "matrix name")
    s = read(f"FiveInverse{n}", TABLE)
    cols = list(zip(*matrix(s, "B"), strict=True))
    inverse(matrix(s, "A"), cols, M)
    # The coefficient of X^3 t^4 is in slot 19, active column 15.
    col = cols[15]
    left, dl = arm(a, p, "L")
    right, dr = arm(a, q, "R")
    def dot(y):
        d = [(y >> (12*j)) % 4096 for j in range(39)]
        require(y >> 468 == 0 and max(d) < M, "packed derivative")
        return sum(x*y for x, y in zip(d, col)) % M
    result = []
    for i, z in zip((4,3,2,1), (-1,1,0,-1)):
        require((q*left[i] - p*right[i] - (q-p)*z) % M == 0, "shared shape")
        v = q*dot(dl[i]) + col[38]*left[i] - p*dot(dr[i]) - col[37]*right[i] - (col[38]-col[37])*z
        result.append((q-p)*v % M)
    return (a,p,q), result


def five():
    data = dict(entry(n) for n in range(60))
    pairs = list(combinations(MARKS, 2))
    require(set(data) == {(a,p,q) for a,p,q in product(SCALES, MARKS, MARKS) if p != q}, "ordered cases")
    rows = [data[SCALES[0],p,q] for p, q in pairs]
    for a in SCALES:
        for (p,q), vals in zip(pairs, rows):
            require(vals == data[a,p,q] == data[a,q,p], "order and scale independence")
    squares = [[v*v % M for v in r] for r in rows]
    require(len(set(sum(squares, [])) - {0}) == 40, "separation")
    text = read("Chapter10SpeedTable", SOURCE)
    actual = numbers(text.split("def pairValues", 1)[1].split(":=", 1)[1].split("def pairIndex")[0])
    require(actual == sum(rows, []), "speed table")
    for i, name in enumerate(("pairLeft", "pairRight")):
        require(numbers(row(text, name)) == [p[i] for p in pairs], "pair labels")
    return [[*p, *r] for p, r in zip(pairs, squares)]


def manuscript(s, values, squares):
    h, a, b, q = values
    t = s.split(r"\topic{A fiber with five real marks}", 1)[1].split(r"\topic{One pair of boxes}", 1)[0]
    require(f"H_*={h}$" in t, "printed clearing")
    rows = re.findall(r"(?m)^.*?&\s*(-?\d+)(?:\\\\.*)?$", t.split(r"\end{array}", 1)[0])
    require([int(v) for v in rows] == a, "printed shared data")
    for i, (c, d, e) in enumerate(b):
        piece = t.split(f"B_{i}(v)&=", 1)[1].split(r"\qquad", 1)
        require(piece[0].strip().removesuffix("&").rstrip() == f"{e}v^2{d:+}v" + r"\\" and
                piece[1].splitlines()[0] in (f"{c:+}," + r"\\", f"{c:+} ."), "printed affine row")
    require(all(r.rstrip("\\") == f"{i}&{v}" for i, (r, v) in enumerate(zip(
        t.split(r"j&q_j\\ \hline", 1)[1].split(r"\end{array}", 1)[0].strip().splitlines(), q, strict=True))), "printed quintic")
    require(all(f"({l},{r})" in t for l,r in INTERVALS), "printed intervals")
    for items in (MARKS, SCALES):
        require(",".join(map(str, items)) in t.replace(" ", "").replace("\\", ""), "printed residues")
    speed = t.split(r"\begin{array}{rr|rrrr}", 1)[1].split(r"\end{array}", 1)[0]
    require([numbers(r) for r in speed.splitlines() if r and r[0].isdigit()] == squares, "printed speeds")


def run(text=None):
    for m in (421, M):
        require(all(m % t for t in range(2, isqrt(m)+1)), "prime modulus")
    values = fiber()
    seven()
    squares = five()
    if text is not None:
        manuscript(text, values, squares)
    return squares


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex", type=Path, help="the second edition physical-full.tex")
    args = parser.parse_args()
    result = run(args.tex.read_text(encoding="utf8") if args.tex else None)
    print("Chapter 10 arithmetic, 81 inverse products, minors 145 and 178, 40 distinct nonzero residues")
    print("\n".join(" ".join(map(str, r)) for r in result))
