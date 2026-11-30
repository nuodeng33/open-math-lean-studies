"""Reconstruct and check the F_65521 graph, its K norm, and all finite norm zeros."""
from pathlib import Path
import hashlib
import json
import time

import numpy as np
from flint import nmod_mat, nmod_poly, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

ROOT = Path(__file__).resolve().parent
PRIME = 65521
if not __debug__:
    raise RuntimeError("Run without -O so that all certificate checks execute.")


def poly(values):
    return nmod_poly(list(map(int, values)), PRIME)


def product_tree(points):
    x = poly([0, 1])
    levels = [[x - int(b) for b in points]]
    while len(levels[-1]) > 1:
        row = levels[-1]
        levels.append([row[i] * row[i+1] if i+1 < len(row) else row[i]
                       for i in range(0, len(row), 2)])
    return levels


def evaluate(levels, f):
    residues = [f % levels[-1][0]]
    for row in reversed(levels[:-1]):
        residues = [residues[i//2] % g for i, g in enumerate(row)]
    return [int(g[0]) for g in residues]


def interpolate(levels, values, weights):
    seq = [poly([int(v)*w % PRIME]) for v, w in zip(values, weights)]
    for row in levels[:-1]:
        seq = [seq[i]*row[i+1] + seq[i+1]*row[i] if i+1 < len(seq) else seq[i]
               for i in range(0, len(seq), 2)]
    return seq[0]


def coeff_matrix(polys):
    height = max(f.degree() for f in polys) + 1
    mat = np.zeros((height, len(polys)), dtype=np.int64)
    for j, f in enumerate(polys):
        mat[:len(f), j] = list(map(int, f))
    return mat


def columns_at_s(mat, s):
    power = np.array([pow(s, j, PRIME) for j in range(mat.shape[1])], dtype=np.int64)
    return poly(mat @ power % PRIME)


def in_residue_field(modulus, matrices):
    field = fq_default_ctx(modulus=fmpz_mod_poly_ctx(PRIME)(list(map(int, modulus))),
                           fq_type="FQ_NMOD")
    ring = fq_default_poly_ctx(field)
    width = max(a.shape[1] for a in matrices)
    basis = np.zeros((width, modulus.degree()), dtype=np.int64)
    power, x = poly([1]), poly([0, 1])
    for j in range(width):
        basis[j, :len(power)] = list(map(int, power))
        power = power*x % modulus
    return [ring([field(row.tolist()) for row in mat @ basis[:mat.shape[1]] % PRIME])
            for mat in matrices]


def main():
    start = time.monotonic()
    spec = json.loads((ROOT/"specification.json").read_text(encoding="utf-8"))
    assert spec["prime"] == PRIME and spec["degree"] == 132 and spec["a"] == 2
    path = ROOT/"coefficient-samples.u16"
    assert hashlib.sha256(path.read_bytes()).hexdigest() == spec["input_sha256"]
    raw = np.fromfile(path, dtype="<u2").reshape(-1, 265)
    n = len(raw)
    assert n == spec["rows"] == 1535 and (raw < PRIME).all()
    xs = raw[:, 0].astype(np.int64)
    assert np.all(np.diff(xs) > 0)
    Fvals = np.column_stack((raw[:, 1:133], np.ones(n, dtype=np.uint16))).astype(np.int64)
    Gvals = raw[:, 133:].astype(np.int64)
    for row in Fvals:
        f = poly(row)
        assert f.gcd(f.derivative()).degree() == 0
    levels = product_tree(xs)
    bary = [pow(v, -1, PRIME) for v in evaluate(levels, levels[-1][0].derivative())]
    D = poly(spec["common_denominator"])
    scale = np.asarray(evaluate(levels, D), dtype=np.int64)
    assert scale.all() and D.degree() == 511 and int(D[511]) == 1

    def lift(a):
        products = a * scale[:, None] % PRIME
        out = [interpolate(levels, col, bary) for col in products.T]
        assert all(evaluate(levels, f) == col.tolist() for f, col in zip(out, products.T))
        return out

    fcols, gcols = lift(Fvals), lift(Gvals)
    assert fcols[-1] == D
    common = D
    for f in fcols:
        common = common.gcd(f)
    assert common == 1
    F, G = coeff_matrix(fcols), coeff_matrix(gcols)
    Fs = F[:, 1:] * np.arange(1, F.shape[1], dtype=np.int64) % PRIME
    assert F.shape == (1229, 133) and G.shape == (1227, 132)

    # A candidate denominator of degree <= cap must annihilate these exact
    # Lagrange moments. Multiples of D through degree cap-1228 already fit.
    cap = spec["graph_bound"]
    vand = np.empty((n, n-1), dtype=np.int64)
    vand[:, 0] = bary
    for j in range(1, n-1):
        vand[:, j] = vand[:, j-1] * xs % PRIME
    moments = Fvals.T.copy() @ vand % PRIME
    rng = np.random.default_rng(1143912)
    mixtures = rng.integers(0, PRIME, size=(24, len(moments)), dtype=np.int64) @ moments % PRIME
    wanted = cap + 1 - (1 + cap - 1228)
    for count in (12, 16, 24):
        checks = np.vstack([np.lib.stride_tricks.sliding_window_view(m, cap+1)
                            for m in mixtures[:count]])
        rank = nmod_mat(checks.tolist(), PRIME).rank()
        if rank == wanted:
            break
    assert cap == 1398 and rank == wanted == 1228
    pole_cap = spec["coordinate_pole_bound"]
    assert max(1226 + pole_cap, 1228 + pole_cap) < n
    print(f"Graph bidegree (1228,132), denominator degree 511, moment rank {rank}.")
    print("K-directional numerator bidegree (1226,131), extra denominator 1.")

    # Get the constant squareclass from one regular resultant. Determine
    # the identity over the whole rational function field from the degree cap.
    A = poly(F[-1])
    assert A.degree() == 27 and A.gcd(A.derivative()) == 1
    needed = 2*pole_cap+5
    checked, constant = 0, None
    for j in range(PRIME):
        s = (93+1153*j) % PRIME
        f = columns_at_s(F, s)
        if f.degree() != 1228:
            continue
        f *= pow(int(f[1228]), -1, PRIME)
        g, derivative = columns_at_s(G, s), columns_at_s(Fs, s)
        d = int(f.resultant(derivative))
        if not d:
            continue
        value = int(f.resultant(g)) * pow(d, -1, PRIME) % PRIME
        ratio = value * pow(int(A(s)), -2, PRIME) % PRIME
        if constant is None:
            constant = ratio
        assert ratio == constant
        checked += 1
        if checked == needed:
            break
    assert checked > 54 + pole_cap and checked == 481 and constant == 37573
    H = A * pow(5965, -1, PRIME)
    assert H**2 == constant*A**2 and int((H**2)(0)) == 26071
    factors = H.factor()[1]
    assert sorted((m.degree(), mult) for m, mult in factors) == [(2,1),(12,1),(13,1)]
    print(f"Norm = 37573 * lc_b(F)^2 = H(s)^2; deg H=27, N(0)=26071; {checked} regular resultants.")
    # All b-finite points have unit K and unramified projections. At z=1/b=0
    # the three derivative/numerator units distinguish a single double zero.
    for m, _ in factors:
        f, g, derivative = in_residue_field(m, (F, G, Fs))
        assert f.degree() == 1227 and f.gcd(g).degree() == 0
        assert f.gcd(derivative).degree() == 0 and f.gcd(f.derivative()).degree() == 0
        assert A.derivative() % m and poly(F[-2]) % m and poly(G[-1]) % m
    print("Three smooth b=infinity closed points (degrees 2,12,13), each with ord(K)=2; finite-b gcds are units.")
    print("H ascending coefficients:", list(map(int, H)))
    print(f"Verified in {time.monotonic()-start:.2f} seconds.")


if __name__ == "__main__":
    main()
