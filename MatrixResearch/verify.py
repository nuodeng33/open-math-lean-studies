"""Check the geometric four-stage collocation certificate using only exact arithmetic."""

from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb, prod
import json
from pathlib import Path


N = 4
MASKS = range(1 << N)
INDICES = range(N)


def equation_coefficients():
    """C[k][mask][d] is the signed coefficient of q^d * prod(z[mask]) in F[k]."""
    coeff = [[[0] * 11 for _ in MASKS] for _ in INDICES]
    for p in permutations(INDICES):
        degree = sum(i * pi for i, pi in enumerate(p)) - 4
        sign = (-1) ** sum(p[i] > p[j] for i in INDICES for j in range(i + 1, N))
        for k in range(1, N + 1):
            ck = coeff[k - 1]
            ck[0][degree] -= sign * comb(N, k)
            for subset in combinations(INDICES, k):
                mask = sum(1 << i for i in subset)
                ck[mask][degree] += sign * prod(p[i] + 1 for i in subset)
    return coeff


C = equation_coefficients()


def mul(a, b):
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return out


def add_to(target, poly, scale=1):
    target.extend([0] * (len(poly) - len(target)))
    for j, y in enumerate(poly):
        target[j] += scale * y


def determinant(rows):
    return sum(
        (-1) ** sum(p[i] > p[j] for i in INDICES for j in range(i + 1, N))
        * prod(rows[i][p[i]] for i in INDICES) for p in permutations(INDICES)
    )


def parse_patch(patch):
    # b, s, R and the radius share the power-of-two denominator.
    den = 1 << patch["bits"]
    b = [Q(v, den) for v in patch["b"]]
    s = [Q(v, den) for v in patch["s"]]
    inv = [[Q(v, den) for v in row] for row in patch["R"]]
    return Q(patch["lo"]), Q(patch["hi"]), b, s, Q(patch["r"], den), inv


def map_coefficients(lo, hi, b, slope, radius, inv):
    """Expand H in u and the square-free correction monomials indexed by mask."""
    mid, half = (lo + hi) / 2, (hi - lo) / 2
    powers = [[Q(1)]]
    for _ in range(10):
        powers.append(mul(powers[-1], [mid, half]))
    zprod = [[Q(1)]]
    for mask in range(1, 1 << N):
        bit = mask & -mask
        i = bit.bit_length() - 1
        zprod.append(mul(zprod[mask ^ bit], [b[i], slope[i]]))
    out = [[[] for _ in MASKS] for _ in INDICES]
    for mask in MASKS:
        # Compose in q first. Combining the residual equations with R before
        # inserting correction variables keeps cancellations in the exact sum.
        base = []
        for k in INDICES:
            pol = []
            for j, v in enumerate(C[k][mask]):
                if v:
                    add_to(pol, powers[j], v)
            base.append(pol)
        submask = mask
        while True:
            weight = radius ** submask.bit_count()
            for i in INDICES:
                pre = []
                for k in INDICES:
                    if base[k]:
                        add_to(pre, base[k], -inv[i][k] * weight / radius)
                if pre:
                    add_to(out[i][submask], mul(pre, zprod[mask ^ submask]))
            if not submask:
                break
            submask = (submask - 1) & mask
    for i in INDICES:
        add_to(out[i][1 << i], [1])
    return out


def bounds(params):
    rows = map_coefficients(*params)
    out = []
    for row in rows:
        norms = [sum(abs(c) for c in poly) for poly in row]
        out.append((sum(norms), sum(m.bit_count() * norms[m] for m in MASKS)))
    return out


def verify(record):
    patches = record["patches"]
    if not patches or record["dimension"] != N:
        raise ValueError("Missing four-stage patches")
    end, largest_self, largest_lip = Q(1, 3), Q(0), Q(0)
    for idx, patch in enumerate(patches):
        lo, hi, b, s, radius, inv = params = parse_patch(patch)
        if lo != end or lo >= hi or radius <= 0:
            raise ValueError(f"Invalid parameter box {idx}")
        if min(b[i] - abs(s[i]) - radius for i in INDICES) <= 0:
            raise ValueError(f"Diagonal positivity failed at box {idx}")
        if determinant(inv) == 0:
            raise ValueError(f"Singular preconditioner at box {idx}")
        row_bounds = bounds(params)
        self_norm, lip = (max(v) for v in zip(*row_bounds))
        if self_norm >= 1 or lip >= 1:
            raise ValueError(f"Exact contraction check failed at box {idx}")
        largest_self, largest_lip = max(largest_self, self_norm), max(largest_lip, lip)
        end = hi
    if end != Q(1, 2):
        raise ValueError("Final endpoint is not 1/2")
    return len(patches), largest_self, largest_lip


if __name__ == "__main__":
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate", type=Path, nargs="?", default=Path(__file__).with_name("certificate.json"))
    args = p.parse_args()
    result = verify(json.loads(args.certificate.read_text(encoding="utf-8")))
    print(f"{result[0]} contiguous boxes checked; sup map < {int(result[1]*1000000)+1}/1000000; "
          f"Lipschitz constant < {int(result[2]*1000000)+1}/1000000.")
