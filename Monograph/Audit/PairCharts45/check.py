"""Verify two proposed sets of marked charts over prime fields, with integer arithmetic.

Coordinates follow Marks45.unpack. The seventh-product map is computed in
F_p[t,U,e,v]/(U^4, e^3, v^2-sigma*v+pi).  Here e is a perturbation.
The calculation specializes the nilpotent table only.
"""

import argparse
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
SLOTS = [i for i in range(3, 43) if i != 4]
CUBIC = [SLOTS.index(4*i+3) for i in range(9)]


class Poly:
    """Sparse t, U, e, v polynomial before division in v."""

    def __init__(self, p, terms):
        self.p = p
        self.terms = {k: a % p for k, a in terms.items() if a % p}

    def __add__(self, other):
        assert self.p == other.p
        out = self.terms.copy()
        for k, b in other.terms.items():
            out[k] = out.get(k, 0) + b
        return Poly(self.p, out)

    def __sub__(self, other):
        return self + (-1)*other

    def __rmul__(self, a):
        return Poly(self.p, {k: a*b for k, b in self.terms.items()})

    def __mul__(self, other):
        assert self.p == other.p
        out = {}
        for (i, u, e, v), a in self.terms.items():
            for (j, w, f, r), b in other.terms.items():
                if u+w < 4 and e+f < 3:
                    key = (i+j, u+w, e+f, v+r)
                    out[key] = out.get(key, 0) + a*b
        return Poly(self.p, out)

    def part(self, degree):
        return Poly(self.p, {(i, u, e, 0): c for (i, u, e, v), c in self.terms.items()
                             if v == degree})

    def reduce(self, sigma, pi):
        """Long division by the monic quadratic, including varying sigma and pi."""
        top = max([1] + [key[3] for key in self.terms])
        coeff = [self.part(i) for i in range(top+1)]
        for i in range(top, 1, -1):
            coeff[i-1] = coeff[i-1] + sigma*coeff[i]
            coeff[i-2] = coeff[i-2] - pi*coeff[i]
        return coeff[:2]

    def get(self, i, u=0, e=0):
        return self.terms.get((i, u, e, 0), 0)


def evaluate(p, z, dz):
    assert len(z) == len(dz) == 39
    t = Poly(p, {(1, 0, 0, 0): 1})
    u = Poly(p, {(0, 1, 0, 0): 1})
    v = Poly(p, {(0, 0, 0, 1): 1})
    entries = [Poly(p, {(0, 0, 0, 0): x, (0, 0, 1, 0): y}) for x, y in zip(z, dz)]
    k, h, j, n, i, b, g, ell, a, r, s = entries[:11]
    sigma, pi = entries[37:]
    H = t*t + k*t*u + n*t*u*u + g*u*u*u
    T = (t*t*t + u*(h*t*t + j*t) + u*u*(i*t*t + b*t)
         + u*u*u*((g+n*h+k*i-2*k*n)*t + ell))
    line = [x+v*y for x, y in zip(entries[11:24], entries[24:37])]
    x, y, d, k1, e1, k2, e2, c3, c2, c1, c0, d1, d2 = line
    N = H + y*t + k1*u + k2*u*u
    M = T + pow(2, -1, p)*(d*t + e1*u + e2*u*u)
    read = c3*T + c2*H + c1*t + c0 + d1*u + d2*u*u
    G, slope = (x*N*N + N*M + v*M*M + read).reduce(sigma, pi)
    F = slope - a*G
    out = F*G + r*T + s*H
    assert all(vv == 0 and 4*tt+uu <= 44 for tt, uu, _, vv in out.terms)
    assert out.get(11) == 1 and out.get(10, 3) == 0
    assert [G.get(t) for t in range(6)] == [p-1, p-1, 0, 1, p-1, 1]
    return [[out.get(j//4, j % 4, e) for j in SLOTS]
            + [G.get(i, 0, e) for i in (4, 3, 2, 1)] for e in range(3)]


def columns(rows):
    return [list(x) for x in zip(*rows, strict=True)]


def product(a, b, p):
    bt = columns(b)
    assert all(len(row) == len(b) for row in a)
    return [[sum(i*j for i, j in zip(row, col)) % p for col in bt] for row in a]


def subtract(a, b, p):
    return [[(i-j) % p for i, j in zip(x, y, strict=True)]
            for x, y in zip(a, b, strict=True)]


def identity(n):
    return [[int(i == j) for i in range(n)] for j in range(n)]


def eliminate(a, p, invert=False):
    n, m = len(a), len(a[0])
    assert all(len(v) == m for v in a)
    assert not invert or n == m
    b = [x+y for x, y in zip(a, identity(n))] if invert else [x[:] for x in a]
    r, det = 0, 1
    for col in range(m):
        pivot = next((j for j in range(r, n) if b[j][col] % p), None)
        if pivot is None:
            continue
        if pivot != r:
            b[r], b[pivot] = b[pivot], b[r]
            det = -det
        val = b[r][col]
        det = det*val % p
        inv = pow(val, -1, p)
        b[r] = [(v*inv) % p for v in b[r]]
        for j in range(n):
            factor = b[j][col]
            if j != r and factor:
                b[j] = [(x-factor*y) % p for x, y in zip(b[j], b[r])]
        r += 1
    if not invert:
        return r
    assert r == n
    right = [row[m:] for row in b]
    assert product(a, right, p) == product(right, a, p) == identity(n)
    return det, right


def witness(p, item):
    """Reconstruct all 39 derivative columns and, where needed, the second term."""
    point = item["point"]
    assert len(point) == 39 and all(type(x) is int and 0 <= x < p for x in point)
    base, zero, zero2 = evaluate(p, point, [0]*39)
    assert not any(zero+zero2)
    assert [base[j] for j, i in enumerate(SLOTS) if i % 4 != 3] == [0]*29
    assert base[SLOTS.index(39)] == 4
    derivative = []
    for direction in identity(39):
        row, col, _ = evaluate(p, point, direction)
        assert row == base
        derivative.append(col)
    jac = columns(derivative)
    rank = eliminate(jac[:39], p)
    certificate = {"at": base, "derivative": jac, "rank": rank}
    regularized = [row[:] for row in jac]
    mixed = "kernel" in item
    if mixed:
        z = item["kernel"]
        assert rank == 38 and len(z) == 39 and z[37] == 1
        row, dz, quadratic = evaluate(p, point, z)
        assert row == base and not any(dz)
        assert product(jac, [[t] for t in z], p) == [[0]]*43
        certificate["second_coefficient"] = quadratic
        for a, b in zip(regularized, quadratic):
            a[37] = b
    else:
        assert rank == 39
    determinant, inverse = eliminate(regularized[:39], p, True)
    shape = product(regularized[39:], inverse, p)
    certificate.update(determinant=determinant, inverse=inverse,
                       shape=[[row[j] for j in CUBIC] for row in shape],
                       normal=[inverse[37 if mixed else 38][j] for j in CUBIC])
    return certificate


def marked_pairs(points, prime):
    """Check that the proposed points are consistent as an unordered set of secants."""
    marks, incidence = {}, []
    for item in points:
        z = item["point"]
        assert z[:11] == points[0]["point"][:11]
        k, h, _, n, i, _, g = z[:7]
        assert (g-n*(h-k)-k*(i-n)+2*(h-k)*(i-n)) % prime
        sigma, pi = z[37:]
        roots = [i for i in range(prime) if (i*i-sigma*i+pi) % prime == 0]
        assert roots
        if len(roots) == 1:
            assert roots == [0] and sigma == pi == 0
            roots = [0, 0]
        assert len(roots) == 2
        for v in roots:
            arm = tuple((a+v*b) % prime for a, b in zip(z[11:24], z[24:37]))
            assert marks.setdefault(v, arm) == arm
            assert (1-4*v*arm[0]) % prime
        incidence.append(tuple(roots))
    assert len(set(incidence)) == len(incidence)
    return marks, incidence


def five(points):
    p = 1583
    marks, pairs = marked_pairs(points, p)
    assert sorted(pow(v, -1, p) for v in marks) == [783, 801, 831, 884, 1476]
    assert set(pairs) == set(combinations(sorted(marks), 2))
    data = [witness(p, x) for x in points]
    assert len({tuple(item["at"]) for item in data}) == 1
    dets = [x["determinant"] for x in data]
    assert dets == [366, 664, 85, 343, 534, 127, 464, 1206, 1161, 1429]
    slopes = {pair: x["shape"] for pair, x in zip(pairs, data)}
    triples = list(combinations(sorted(marks), 3))
    normals = []
    for i, j, k in triples:
        delta = subtract(slopes[i, j], slopes[i, k], p)
        assert eliminate(delta, p) == 1
        normals.append(next(row[:3] for row in delta if any(row)))
    assert all(eliminate(list(pair), p) == 2 for pair in combinations(normals, 2))
    full = 0
    for group in combinations(range(10), 3):
        rank = eliminate([normals[i] for i in group], p)
        assert rank == len(set().union(*(triples[i] for i in group))) - 2
        full += rank == 3
    assert full == 100
    print("1583: 10 regular charts, 45 independent pairs, 100 independent triples")
    return data


def joint(points):
    p = 101
    marks, pairs = marked_pairs(points, p)
    assert 0 in marks and sorted(pow(v, -1, p) for v in marks if v) == [15, 75, 97]
    assert pairs[0] == (0, 0) and set(pairs[1:]) == set(combinations(sorted(marks), 2))
    assert [i for i, v in enumerate(points) if "kernel" in v] == [1, 2, 3]
    data = [witness(p, x) for x in points]
    assert len({tuple(item["at"]) for item in data}) == 1
    assert [data[0]["at"][j] for j in CUBIC] == [0, 30, 48, 15, 8, 29, 87, 77, 54]
    assert [x["determinant"] for x in data] == [9, 83, 37, 27, 80, 2, 97]
    normals = [x["normal"] for x in data[:4]]
    sigma = [data[0]["inverse"][37][j] for j in CUBIC]
    assert eliminate([r[:4] for r in normals], p, True)[0] == 20
    assert eliminate([r[:5] for r in normals+[sigma]], p, True)[0] == 5
    for pair in combinations(data, 2):
        delta = [r[:4] for r in subtract(pair[0]["shape"], pair[1]["shape"], p)]
        assert eliminate(delta, p) >= 1
        assert eliminate([sigma[:4], normals[0][:4]]+delta, p) >= 3
    print("101: 7 charts, 3 mixed second coefficients, minors 20 and 5, 21 separations")
    return data


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path, help="write proposed matrix certificates to a new file")
    args = parser.parse_args()
    seeds = (HERE/"seeds.json").read_bytes()
    assert sha256(seeds).hexdigest() == "7dd0a7320ff06479e0a8d8dcca9c3cf4901e72e74ea0bfd3203c60f4e239722c"
    points = json.loads(seeds)
    assert set(points) == {"1583", "101"}
    data = {"1583": five(points["1583"]), "101": joint(points["101"])}
    blob = (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode()
    assert sha256(blob).hexdigest() == "ee0ca275f9c24fd1f6148f12bbf60a860362ff1fc5dc8f9ff9c65193b4665674"
    print("matrix certificate", sha256(blob).hexdigest(), len(blob), "bytes")
    if args.emit:
        with args.emit.open("xb") as f:
            f.write(blob)


if __name__ == "__main__":
    main()
