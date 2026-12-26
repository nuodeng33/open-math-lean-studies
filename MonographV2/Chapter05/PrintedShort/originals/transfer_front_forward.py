"""Forward checks of six-layer linearized gates over F_1009.

Only python-flint is required. Each example starts an independent LCG.
A = widths, including the width of the initial power list.
The optional u and d6 arguments to forward set the output width and the
terminal degree bound. Return (length, rank, initial-list det, Jacobian det).
"""

from flint import nmod_mat, nmod_poly

P = 1009
TEMPLATES = (
    ((1, 1, 2, 5, 7, 9, 9), 136),
    ((1, 1, 2, 5, 7, 8, 8), 136),
    ((1, 1, 2, 5, 7, 7, 7), 136),
    ((1, 2, 2, 7, 8, 8, 8), 176),
    ((1, 2, 3, 6, 8, 8, 8), 192),
    ((1, 1, 2, 4, 5, 5, 5), 128),
    ((1, 2, 3, 6, 7, 7, 7), 192),
    ((2, 2, 4, 8, 9, 9, 9), 256),
)


def stream(seed):
    while True:
        seed = 48271 * seed % 2147483647
        yield seed % P


def low(f, n):
    # Polynomial indexing returns zero past its end. No slicing by degree.
    return [int(f[i]) for i in range(n)]


def combine(scalars, values):
    out = nmod_poly([], P)
    for a, v in zip(scalars, values):
        out += a * v
    return out


def forward(A, u=None, d6=None, seed=1234):
    if u is None:
        u = A[-1]
    if d6 is None:
        d6 = dict(TEMPLATES)[tuple(A)]
    if not (len(A) == 7 and min(A) >= 1 and u > 0):
        raise ValueError("Use seven positive widths and a positive output width")
    rng = stream(seed)

    def side(q, n):
        shift = nmod_poly([next(rng) for _ in range(q + 1)], P)
        return shift, [next(rng) for _ in range(n)]

    x = nmod_poly([0, 1], P)
    values = [x**i for i in range(A[0])]
    tangent = [{} for _ in values]
    controls = []
    d = A[0]
    for layer in range(1, 7):
        n = len(values)  # all gates in this layer see exactly the same prefix
        upper = d6 >> (6 - layer)
        if upper < 2 * d:
            raise ValueError("Insufficient degree allowance for a layer")
        q = upper - d
        for _ in range(A[layer]):
            i = len(values)
            # Draw both sides of the source, then both sides of the target.
            source = [side(q, n), side(q, n)]
            target = [side(q, n), side(q, n)]
            z = sum(
                (shift * combine(weights, values[:n]) for shift, weights in source),
                nmod_poly([], P),
            )
            if z.degree() >= upper:
                raise ArithmeticError("source degree")
            # Every key (gate,side,old register) is one variation of a
            # coefficient from this source to this target. Propagate only
            # from old registers to new registers. The source stays fixed.
            dz = {}
            for b, (shift, weights) in enumerate(target):
                for j in range(n):
                    key = (i, b, j)
                    controls.append(key)
                    dz[key] = shift * values[j]
                part = {}
                for a, previous in zip(weights, tangent[:n]):
                    if a:
                        for key, col in previous.items():
                            term = a * col
                            part[key] = term if key not in part else part[key] + term
                for key, col in part.items():
                    term = shift * col
                    dz[key] = term if key not in dz else dz[key] + term
            if any(v.degree() >= upper for v in dz.values()):
                raise ArithmeticError("variation degree")
            values.append(z)
            tangent.append(dz)
        d = upper

    N = sum(A)
    if N != len(values):
        raise ArithmeticError("register count")
    # The number of cross coefficients is twice the number of pairs of
    # registers in different layers, plus N separate output weights per row.
    L = u * N + N * N - sum(a * a for a in A)
    if len(controls) + u * N != L:
        raise ArithmeticError("control count")
    base, extra = divmod(L, u)
    heights = [base] * (u - extra) + [base + 1] * extra
    if max(heights) > d6:
        raise ValueError("Terminal degree bound below the requested height")
    readout = [[next(rng) for _ in range(N)] for _ in range(u)]
    V = nmod_mat([low(v, N) for v in values], P)
    small = int(V.det())

    # Each input direction gives a row. Readout rows come first. The gate
    # order here only controls the determinant sign, after differentiation.
    rows = []
    start = 0
    for h in heights:
        for v in values:
            rows.append([0] * start + low(v, h) + [0] * (L - start - h))
        start += h
    for key in sorted(controls, key=lambda t: (-t[0], t[1], t[2])):
        row = []
        nonzero = [(j, dz[key]) for j, dz in enumerate(tangent) if key in dz]
        for h, weights in zip(heights, readout):
            out = nmod_poly([], P)
            for j, col in nonzero:
                out += weights[j] * col
            row.extend(low(out, h))
        rows.append(row)
    mat = nmod_mat(rows, P)
    large = int(mat.det())
    rank = L if large else mat.rank()
    return L, rank, small, large


if __name__ == "__main__":
    for widths, bound in TEMPLATES:
        result = forward(widths, d6=bound)
        print(widths, bound, *result, flush=True)
        length, rank, small, large = result
        if not small or not large or rank != length:
            raise ArithmeticError("singular test")
    print("PASS")
