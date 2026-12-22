"""Independent integer calculation for the fixed 34-parameter example.

Python 3.10+, standard library only. No Lean implementation is executed.
"""

from __future__ import annotations

from hashlib import sha256
from math import prod
from pathlib import Path
from random import Random
import re

HERE = Path(__file__).resolve().parent
P = 101
SAMPLE = (3, 4, 5, 8, 3, 6, 8, 8, 5, 2, 5, 7, 5, 8, 1, 7, 5, 6,
          4, 2, 1, 6, 5, 4, 2, 6, 2, 6, 4, 5, 6, 1, 6, 5)
ACTIVE = [j for j in range(34) if j != 29]
N = range(33)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def add(a, b):
    out = a.copy()
    for k, v in b.items():
        out[k] = out.get(k, 0) + v
    return out


def multiply(a, b):
    # In Z[X,E]/(E^2), with no truncation in X.
    out = {}
    for (i, u), x in a.items():
        for (j, v), y in b.items():
            if u+v < 2:
                key = i+j, u+v
                out[key] = out.get(key, 0) + x*y
    return out


def column(j):
    w = [{(0, 0): x} for x in SAMPLE]
    w[j][0, 1] = 1
    regs = [{(i, 0): 1} for i in range(3)]

    def operand(lead, start):
        a = regs[lead]
        for s in range(1, lead):
            a = add(a, multiply(w[start+s-1], regs[s]))
        return a

    regs.append(multiply(operand(2, 0), regs[2]))
    for i, left, k, right in ((3, 1, 3, 3), (4, 5, 3, 8), (5, 10, 4, 14), (6, 17, 5, 22)):
        regs.append(multiply(operand(i, left), operand(k, right)))
    result = {}
    for q, a in enumerate(regs):
        result = add(result, multiply(w[26+q], a))
    require(max(i for i, _ in result) == 32 and result[32, 0] == 5, "leading term")
    return [result.get((i, 1), 0) for i in N]


def scalar(w, x):
    m = P*P
    a = x*x % m
    b = ((a+w[0]*x)*a) % m
    c = ((b+w[1]*x+w[2]*a)*(b+w[3]*x+w[4]*a)) % m
    d = ((c+w[5]*x+w[6]*a+w[7]*b)*(b+w[8]*x+w[9]*a)) % m
    e = ((d+w[10]*x+w[11]*a+w[12]*b+w[13]*c)*(c+w[14]*x+w[15]*a+w[16]*b)) % m
    f = ((e+w[17]*x+w[18]*a+w[19]*b+w[20]*c+w[21]*d) *
         (d+w[22]*x+w[23]*a+w[24]*b+w[25]*c)) % m
    return sum(v*r for v, r in zip(w[26:], (1, x, a, b, c, d, e, f), strict=True)) % m


def differences():
    result = []
    for i in N:
        row = []
        origin = scalar(SAMPLE, i)
        for j in ACTIVE:
            w = list(SAMPLE)
            w[j] += P
            q, r = divmod((scalar(w, i) - origin) % (P*P), P)
            require(r == 0, f"nondivisible difference {i} {j}")
            row.append(q)
        result.append(row)
    return result


def bareiss(matrix):
    # Fraction-free elimination, dividing exactly at each step over Z.
    a = [list(row) for row in matrix]
    prior = sign = 1
    for j in range(32):
        pivot = next(i for i in range(j, 33) if a[i][j])
        if j != pivot:
            a[j], a[pivot] = a[pivot], a[j]
            sign = -sign
        z = a[j][j]
        for i in range(j+1, 33):
            for k in range(j+1, 33):
                q, r = divmod(z*a[i][k] - a[i][j]*a[j][k], prior)
                require(r == 0, "nonintegral Bareiss step")
                a[i][k] = q
            a[i][j] = 0
        prior = z
    return sign*a[-1][-1]


def factors(a):
    # Swap the first and last rows once, then eliminate without pivoting.
    u = [row.copy() for row in a]
    u[0], u[32] = u[32], u[0]
    l = [[int(i == j) for j in N] for i in N]
    for j in N:
        inv = pow(u[j][j], -1, P)
        for i in range(j+1, 33):
            l[i][j] = u[i][j]*inv % P
            u[i] = [(x-l[i][j]*y) % P for x, y in zip(u[i], u[j])]
    for i in N:
        for j in N:
            v = sum(l[i][k]*u[k][j] for k in N) % P
            require(v == a[32-i if i in (0, 32) else i][j], "triangular mismatch")
    require(-prod(u[i][i] for i in N) % P == 66, "swap sign")
    return l, u


def digest(a):
    body = "".join(" ".join(map(str, row)) + "\n" for row in a)
    return sha256(body.encode("ascii")).hexdigest()


def verify():
    rng = Random(33)
    require(tuple(rng.randrange(1, 9) for _ in SAMPLE) == SAMPLE, "wrong sample")
    coeff = list(map(list, zip(*(column(j) for j in ACTIVE))))
    values = [[sum(i**k*coeff[k][j] for k in N) for j in N] for i in N]
    fd = differences()
    require(fd == [[x % P for x in row] for row in values], "sample mismatch")
    c, s = bareiss(coeff), bareiss(values)
    v = prod(j-i for j in N for i in range(j))
    require(c*v == s and (c % P, v % P, s % P) == (53, 87, 66), "determinants")
    text = (HERE / "Sample.lean").read_text(encoding="utf-8")
    for label, rows in zip(("lo", "hi"), factors(fd)):
        found = re.findall(rf"^private def {label}(\d+) .*?!\[([\d,]+)\]$", text, re.M)
        require([(int(j), list(map(int, x.split(",")))) for j, x in found]
                == list(enumerate(rows)), f"{label} data differ")
    return dict(center_leading=5, fixed_index=29, active=ACTIVE, point=SAMPLE,
                coefficient_det=str(c), sampled_det=str(s), grid_det=str(v),
                residues=dict(coefficient=c % P, sampled=s % P, grid=v % P),
                coefficient_sha256=digest(coeff), sample_mod101_sha256=digest(fd))


if __name__ == "__main__":
    report = verify()
    print("Coefficient determinant over Z", report["coefficient_det"])
    print("Residues modulo 101", report["residues"])
    print("Sampled matrix SHA-256", report["sample_mod101_sha256"])

