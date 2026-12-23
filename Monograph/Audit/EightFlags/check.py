"""Coefficient and first-order certificates for the 32 listed degree-56 programs.

No values at interpolation points are used. Arithmetic on coefficients, including
all their first derivatives, is over the integers before reduction of a matrix.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PRIME = 1009
VARYING = {32, 45, 47, 48, 49, 52, 53, 54, 55, 56, 57}
LOWER = {17, 18, 22, 23, 24, 36, 37, 45, 46}


class Jet:
    __slots__ = ("val", "slope")

    def __init__(self, n, slope=None):
        self.val = n
        self.slope = {} if slope is None else {i: v for i, v in slope.items() if v}

    def __add__(self, y):
        a = self.slope.copy()
        for i, v in y.slope.items():
            a[i] = a.get(i, 0) + v
        return Jet(self.val + y.val, a)

    def __neg__(self):
        return Jet(-self.val, {i: -v for i, v in self.slope.items()})

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        a = {i: v*y.val for i, v in self.slope.items()}
        for i, v in y.slope.items():
            a[i] = a.get(i, 0) + self.val*v
        return Jet(self.val*y.val, a)

    def vanishes(self):
        return self.val == 0 and not self.slope


ZERO, ONE = Jet(0), Jet(1)


def word(text):
    match = re.fullmatch(r"(\d+)\.(\d+)(?::(\d+))?", text)
    assert match is not None
    a, b = map(int, match.groups()[:2])
    z = int(match[3]) if match[3] else a+b
    assert a >= b > 0 and 0 < z <= a+b
    return a, b, z


def product(left, right):
    result = [ZERO]*(len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[i+j] = result[i+j] + x*y
    return result


def evaluate(index, path, seed=42):
    values = []
    stored = {1: [ZERO, ONE]}
    first = {}
    lowered = []
    pivot_info = []

    def parameter():
        nonlocal seed
        seed = seed*48271 % 2147483647
        x = seed % PRIME
        values.append(x)
        return Jet(x, {len(values)-1: 1})

    def factor(a):
        assert a in stored
        return {a: ONE, **{i: parameter() for i in stored if i < a}}

    def combine(weights):
        p = [ZERO]*(max(len(stored[j]) for j in weights))
        for j, v in weights.items():
            for k, x in enumerate(stored[j]):
                p[k] = p[k] + x*v
        return p

    for a, b, z in path:
        assert z not in stored and a in stored and b in stored
        f, g = factor(a), factor(b)
        if z < a+b:
            assert a+b in first
            old_a, old_b, u, v = first[a+b]
            assert (a, b) == (old_a, old_b)
            h = max(i for i in stored if i < a)
            low = max(i for i in stored if i < b)
            deeper = z < max(h+b, a+low)
            assert deeper == (index in LOWER)
            if deeper:
                assert a == b
                for j in sorted((k for k in stored if k < a and k+a > z), reverse=True):
                    # Remove the linear high row, then the two exceptional squares.
                    g[j] = u[j] + v[j] - f[j]
                    if j+a == 2*h:
                        assert index in (22, 45)
                        g[j] = g[j] + (u[h]*v[h] - f[h]*g[h])
            lowered.append((a, b, z))
        else:
            first[z] = (a, b, f, g)
        raw = product(combine(f), combine(g))
        if z != a+b:
            raw = [x-y for x, y in zip(raw, stored[a+b], strict=True)]
        assert all(u.vanishes() for u in raw[z+1:]), (index, a, b, z)
        assert raw[z].val != 0
        # Keep every coefficient, even identically cancelled leading terms.
        stored[z] = raw
        pivot_info.append((z, raw[z].val % PRIME))
    assert len(path) == 8 and len(lowered) == 1 and max(stored) == 56
    assert path[-1][0] <= 48 and path[-1][1] >= 8 and sum(path[-1][:2]) == 56
    assert all(z <= 48 for _, _, z in path[:-1])
    c = parameter()
    y = combine({k: parameter() for k in stored})
    y[0] = y[0]+c
    assert all(u.vanishes() for u in y[57:]) and y[56].val != 0
    assert stored[4][4].val == 1 and not stored[4][4].slope
    tau = stored[4][3]
    gap = Jet(14)*tau*y[56] - y[55]
    assert (index in VARYING) == (gap.val != 0), index
    if index not in VARYING:
        assert gap.vanishes()
    else:
        assert 44 not in stored
    return y[:57], values, pivot_info, tau, gap


def multiply(a, b):
    bt = list(zip(*b, strict=True))
    return [[sum(x*y for x, y in zip(row, col, strict=True)) % PRIME for col in bt]
            for row in a]


def minor(jac):
    n, m = len(jac), len(jac[0])
    assert n == 57 and all(len(row) == m for row in jac)
    eye = [[int(i == j) for j in range(n)] for i in range(n)]
    a = [s+t for s, t in zip(jac, eye)]
    selected = []
    det = 1
    for j in range(m):
        i = len(selected)
        k = next((t for t in range(i, n) if a[t][j]), None)
        if k is None:
            continue
        if i != k:
            a[i], a[k] = a[k], a[i]
            det = -det
        pivot = a[i][j]
        det = det*pivot % PRIME
        scale = pow(pivot, -1, PRIME)
        a[i] = [scale*x % PRIME for x in a[i]]
        for t in range(n):
            if i != t and a[t][j]:
                a[t] = [(x-a[t][j]*y) % PRIME for x, y in zip(a[t], a[i])]
        selected.append(j)
        if len(selected) == n:
            break
    assert len(selected) == n and det
    square = [[row[j] for j in selected] for row in jac]
    inv = [row[m:] for row in a]
    assert multiply(square, inv) == multiply(inv, square) == eye
    return selected, det, inv


def create(index, path):
    output, parameters, pivots, tau, gap = evaluate(index, path)
    jac = [[x.slope.get(i, 0) % PRIME for i in range(len(parameters))] for x in output]
    selected, determinant, inv = minor(jac)
    # Follow the coefficient direction X^3. The other input coordinates are held fixed.
    dt = sum(tau.slope.get(i, 0)*inv[k][3] for k, i in enumerate(selected)) % PRIME
    assert (dt != 0) == (index in VARYING), (index, dt)
    assert all(v for _, v in pivots)
    assert output[56].val % PRIME
    assert (gap.val % PRIME != 0) == (index in VARYING)
    return {"index": index, "path": path, "parameters": parameters, "pivots": pivots,
            "output": [x.val % PRIME for x in output], "columns": selected,
            "minor": [[r[j] for j in selected] for r in jac], "det": determinant,
            "inverse": inv, "quartic": tau.val % PRIME, "gap": gap.val % PRIME,
            "quartic_cubic_direction": dt}


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--emit", type=Path, help="write a new file with the minors and both-sided inverses")
    opts = ap.parse_args()
    raw = (HERE/"paths.tsv").read_bytes().replace(b"\r\n", b"\n")
    assert sha256(raw).hexdigest() == "f91f997aa7fa792645e02f18cd8b72e681906e0b502bbc70c47f00771cac03f9"
    examples = []
    for line in raw.decode().splitlines():
        tag, kind, *items = line.split("\t")
        index = int(tag)
        assert kind == ("lower" if index in LOWER else "direct")
        examples.append(create(index, list(map(word, items))))
    assert len(examples) == len({example["index"] for example in examples}) == 32
    data = (json.dumps(examples,sort_keys=True,separators=(",", ":"))+"\n").encode()
    assert sha256(data).hexdigest() == "a6be886eef361abf62612442d43c81309c422c21c6bf5d6172beffad887444d0"
    print("57 by 57 coefficient minors", [v["det"] for v in examples])
    print("nonzero quartic derivatives", [v["index"] for v in examples if v["quartic_cubic_direction"]])
    print("witness file", sha256(data).hexdigest(), len(data), "bytes")
    if opts.emit:
        with opts.emit.open("xb") as f:
            f.write(data)


if __name__ == "__main__":
    main()
