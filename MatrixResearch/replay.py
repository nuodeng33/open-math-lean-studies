"""Independent replay by determinant sampling and exact polynomial interpolation.

This does not import verify.py, its equation expansion, or the generator.
Only integer/rational arithmetic from the Python standard library is used.
"""

import json
import sys
from fractions import Fraction as Q
from math import factorial
from pathlib import Path


def det(a):
    """Elimination with exact row operations, using nonzero row pivots."""
    a = [list(row) for row in a]
    result = Q(1)
    for j in range(len(a)):
        row = next((k for k in range(j, len(a)) if a[k][j]), None)
        if row is None:
            return Q(0)
        if row != j:
            a[j], a[row] = a[row], a[j]
            result = -result
        pivot = a[j][j]
        result *= pivot
        for k in range(j + 1, len(a)):
            scale = a[k][j] / pivot
            for col in range(j + 1, len(a)):
                a[k][col] -= scale * a[j][col]
    return result


def interpolated(values):
    """Monomial coefficients of the polynomial sampled at 0,1,...,d."""
    diffs = values[:]
    coeffs = [Q(0)] * len(values)
    falling = [1]
    for degree in range(len(values)):
        a = diffs[0] / factorial(degree)
        for j, h in enumerate(falling):
            coeffs[j] += a * h
        falling = [x - degree * y for x, y in zip([0] + falling, falling + [0])]
        diffs = [y - x for x, y in zip(diffs, diffs[1:])]
    return coeffs


def check_one(patch):
    n = 4
    den = 2 ** patch["bits"]
    b, s, mat = patch["b"], patch["s"], patch["R"]
    rho = Q(patch["r"], den)
    left, right = Q(patch["lo"]), Q(patch["hi"])
    if right <= left or rho <= 0 or min(Q(x - abs(v), den) for x, v in zip(b, s)) <= rho:
        raise ValueError("Width or positivity check failed")
    if not det([[Q(x) for x in row] for row in mat]):
        raise ValueError("Singular certificate matrix")
    R = [[Q(x, den) for x in row] for row in mat]
    sample = [[[] for _ in range(16)] for _ in range(4)]
    for u in range(15):
        q = (left + right + (right - left) * u) / 2
        v = [[q ** (i*j) for j in range(n)] for i in range(n)]
        vol = det(v)
        for mask in range(16):
            w = [(mask >> i) & 1 for i in range(n)]
            z = [Q(b[i] + s[i]*u, den) + rho*w[i] for i in range(n)]
            # det of lambda V - Z V diag(1,2,3,4) minus prescribed target.
            # The degree-four term vanishes, so four lambda samples suffice.
            dif = []
            for lam in range(4):
                vals = [[v[i][j]*(lam-(j+1)*z[i]) for j in range(n)] for i in range(n)]
                dif.append((det(vals) - vol*(lam-1)**4) / q**4)
            cf = interpolated(dif)
            f = [-cf[3], cf[2], -cf[1], cf[0]]
            for i in range(n):
                sample[i][mask].append(w[i] - sum(x*y for x,y in zip(R[i], f)) / rho)
    bound, lipschitz = Q(0), Q(0)
    for row in sample:
        coeffs = [interpolated(vals) for vals in row]
        for bit in range(n):
            for m in range(16):
                if m & (1 << bit):
                    coeffs[m] = [v-p for v,p in zip(coeffs[m], coeffs[m ^ (1 << bit)])]
        sizes = [sum(map(abs, vec)) for vec in coeffs]
        bound = max(bound, sum(sizes))
        lipschitz = max(lipschitz, sum(m.bit_count()*v for m,v in enumerate(sizes)))
    if bound >= 1 or lipschitz >= 1:
        raise ValueError("Interpolation replay rejected coefficient bounds")
    return left, right, bound, lipschitz


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("certificate.json")
    cert = json.loads(path.read_text(encoding="utf-8"))
    if cert["dimension"] != 4:
        raise ValueError("Wrong dimension")
    last = Q(1, 3)
    for patch in cert["patches"]:
        lo, hi, bound, lip = check_one(patch)
        if lo != last:
            raise ValueError("Uncovered parameter range")
        print(f"[{lo}, {hi}] coefficient sum < {int(1000000*bound)+1}/1000000, "
              f"Lipschitz constant < {int(1000000*lip)+1}/1000000")
        last = hi
    if last != Q(1,2):
        raise ValueError("Missing final endpoint")
