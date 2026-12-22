"""Exact open-image witnesses by coefficient jets and by reverse differentiation."""

from flint import nmod_mat, nmod_poly

WORDS = {
    (16, 228): (
        (0, 0, 1),
        (1, 1, 1),
        (2, 0, 1),
        (3, 3, 1),
        (4, 2, 1),
        (5, 3, 2),
        (6, 6, 3),
        (8, 8, 3),
        (11, 11, 2),
        (14, 11, 1),
    ),
    (17, 256): (
        (0, 0, 1),
        (1, 1, 1),
        (2, 1, 1),
        (3, 1, 1),
        (4, 4, 2),
        (5, 5, 3),
        (7, 7, 3),
        (10, 10, 4),
        (13, 13, 1),
    ),
    (18, 288): (
        (0, 0, 1),
        (1, 1, 1),
        (2, 2, 1),
        (3, 2, 2),
        (4, 4, 3),
        (6, 6, 3),
        (9, 9, 3),
        (12, 12, 3),
        (15, 12, 1),
    ),
    (19, 320): (
        (0, 0, 1),
        (1, 1, 1),
        (2, 1, 1),
        (3, 1, 1),
        (4, 4, 2),
        (5, 5, 3),
        (7, 7, 3),
        (10, 10, 3),
        (13, 13, 3),
        (16, 10, 1),
    ),
    (20, 354): (
        (0, 0, 1),
        (1, 1, 1),
        (2, 2, 1),
        (3, 1, 2),
        (4, 4, 3),
        (6, 7, 1),
        (9, 6, 3),
        (10, 10, 4),
        (13, 13, 3),
        (17, 13, 1),
    ),
    (21, 390): (
        (0, 0, 1),
        (1, 1, 1),
        (2, 0, 1),
        (3, 3, 2),
        (4, 4, 2),
        (6, 7, 3),
        (8, 8, 4),
        (11, 11, 3),
        (15, 15, 3),
        (18, 11, 1),
    ),
    (22, 432): (
        (0, 0, 1),
        (1, 1, 1),
        (2, 2, 1),
        (3, 2, 2),
        (4, 4, 3),
        (6, 6, 4),
        (9, 9, 3),
        (13, 13, 3),
        (16, 16, 3),
        (19, 9, 1),
    ),
}


def steps(blocks):
    """Take (old register, old register, width), X is index 0."""
    ds = [1]
    gates = []
    for i, j, width in blocks:
        count = len(ds)
        assert width > 0 and 0 <= i < count and 0 <= j < count
        left = tuple(
            l
            for l in range(count)
            if ds[l] <= ds[i] and l != i and (width == 1 or ds[l] < ds[i])
        )
        right = tuple(
            l
            for l in range(count)
            if ds[l] <= ds[j] and l != j and (width == 1 or ds[l] < ds[j])
        )
        a, b = ds[i], ds[j]
        head = a + b
        tail = max(
            max((ds[l] + b for l in left), default=0),
            max((ds[l] + a for l in right), default=0),
        )
        if head <= max(ds):
            raise ValueError((blocks, ds, i, j))
        for repeat in range(width):
            gates.append(((i, left), (j, right), count if repeat else None))
            ds.append(tail if repeat else head)
    return gates, ds


def forward(blocks, p, seed=1):
    gates, ds = steps(blocks)
    assert len(ds) == len(gates) + 1
    x = nmod_poly([0, 1], p)
    zero = nmod_poly([], p)
    values = [(x, {})]
    col = 0

    def line(head, rest):
        nonlocal col, seed
        f, jac = (zero, {}) if head is None else values[head]
        jac = jac.copy()
        for j in rest:
            seed = 48271 * seed % 2147483647
            w = seed % p
            term, gradient = values[j]
            f = f + w * term
            for k, coef in gradient.items():
                jac[k] = jac.get(k, zero) + w * coef
            jac[col] = term
            col += 1
        return f, jac

    for L, R, sub in gates:
        A, da = line(*L)
        B, db = line(*R)
        f = A * B
        d = {
            i: da.get(i, zero) * B + A * db.get(i, zero) for i in da.keys() | db.keys()
        }
        if sub is not None:
            g, dg = values[sub]
            f = f - g
            for i, di in dg.items():
                d[i] = d.get(i, zero) - di
        assert max([f.degree()] + [h.degree() for h in d.values()]) <= ds[len(values)]
        values.append((f, d))
    f, d = line(None, range(len(ds)))
    d[col] = x**0
    r = ds[-1]
    J = nmod_mat([[int(h[j]) for j in range(r + 1)] for h in d.values()], p)
    assert set(d) == set(range(col + 1))
    return f, d, J


def reverse(blocks, r, p):
    # Rebuild every degree bound and the circuit with explicit column indices.
    bounds = {0: 1}
    tape = []
    seed = 1
    pos = 0

    def draw(i):
        nonlocal pos, seed
        seed = 48271 * seed % 2147483647
        pos += 1
        return i, seed % p, pos - 1

    for a, b, num in blocks:
        cut = len(bounds)
        for j in range(num):
            ops = []
            for head in (a, b):
                v = [(head, 1, None)]
                for k in range(cut):
                    if bounds[k] < bounds[head] or (
                        num == 1 and k != head and bounds[k] == bounds[head]
                    ):
                        v.append(draw(k))
                ops.append(v)
            tape.append((*ops, cut if j else None))
            bounds[len(bounds)] = max(
                bounds[i] + bounds[k]
                for i, _, _ in ops[0]
                for k, _, _ in ops[1]
                if not j or i != a or k != b
            )
    out = [draw(i) for i in range(len(bounds))]
    assert r == bounds[len(tape)] == max(bounds.values()) and r < p
    matrix = []
    for x in range(r + 1):
        vals = [x]
        path = []
        for left, right, sub in tape:
            A, B = [sum(vals[i] * c for i, c, _ in op) % p for op in (left, right)]
            vals.append((A * B - (0 if sub is None else vals[sub])) % p)
            path.append((A, B))
        adj = [c for _, c, _ in out]
        row = [0] * (pos + 1)
        row[pos] = 1
        for i, c, h in out:
            row[h] = vals[i]
        value = sum(a * b for a, b in zip(adj, vals, strict=True)) % p
        for idx in reversed(range(len(tape))):
            left, right, sub = tape[idx]
            A, B = path[idx]
            delta = adj[idx + 1]
            if sub is not None:
                adj[sub] = (adj[sub] - delta) % p
            for op, deriv in ((left, B), (right, A)):
                for old, coef, h in op:
                    adj[old] = (adj[old] + coef * delta * deriv) % p
                    if h is not None:
                        row[h] = delta * deriv * vals[old] % p
        matrix.append([value, *row])
    return matrix


def verify(m, r, blocks, p):
    assert m == sum(b[2] for b in blocks)
    f, jac, J = forward(blocks, p)
    assert f.degree() == r and int(f[r]) != 0
    table = reverse(blocks, r, p)
    # All coefficients of every derivative are checked by evaluations on r+1 points.
    V = nmod_mat([[pow(x, j, p) for j in range(r + 1)] for x in range(r + 1)], p)
    values = nmod_mat(
        [
            [int(f[i]) for i in range(r + 1)],
            *[[int(jac[k][j]) for j in range(r + 1)] for k in range(len(jac))],
        ],
        p,
    )
    assert V * values.transpose() == nmod_mat(table, p)
    rank = J.rank()
    assert rank == r + 1 == nmod_mat([v[1:] for v in table], p).rank()
    print(
        "m",
        m,
        "degree",
        r,
        "mod",
        p,
        "lead",
        int(f[r]),
        "columns",
        len(jac),
        "rank",
        rank,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for (m, r), blocks in WORDS.items():
        for p in (1009, 65537):
            verify(m, r, blocks, p)
    print("All coefficient and evaluation matrices agree.")
