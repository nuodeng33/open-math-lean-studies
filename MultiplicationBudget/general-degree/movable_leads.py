"""Exact real open images from movable leading coefficients, with no truncation."""

from math import factorial

from flint import nmod_mat, nmod_poly

WORDS = {
    (20, 355): (
        (0, 0, 1),
        (1, 1, 1),
        (2, 1, 1),
        (3, 1, 1),
        (4, 0, 1),
        (5, 5, 2),
        (6, 6, 3),
        (8, 9, 3),
        (11, 11, 3),
        (14, 14, 3),
        (17, 11, 1),
    ),
    (23, 470): (
        (0, 0, 1),
        (1, 1, 1),
        (2, 2, 1),
        (3, 2, 2),
        (4, 4, 4),
        (6, 6, 4),
        (10, 11, 3),
        (14, 14, 3),
        (17, 17, 3),
        (20, 14, 1),
    ),
    (29, 750): (
        (0, 0, 1),
        (1, 1, 1),
        (2, 2, 1),
        (3, 1, 2),
        (4, 5, 3),
        (6, 6, 4),
        (9, 10, 4),
        (13, 13, 4),
        (17, 17, 4),
        (21, 21, 4),
        (25, 17, 1),
    ),
    (30, 804): (
        (0, 0, 1),
        (1, 1, 1),
        (2, 0, 1),
        (3, 3, 1),
        (4, 1, 1),
        (5, 3, 3),
        (6, 6, 4),
        (9, 10, 4),
        (13, 13, 4),
        (17, 17, 5),
        (21, 21, 4),
        (26, 21, 1),
    ),
}


def rows(blocks):
    caps = [1]
    generators = []
    tied = []
    for a, b, width in blocks:
        first = len(caps)
        assert a < first and b < first and width > 0
        I = [l for l, x in enumerate(caps) if x <= caps[a] and l != a]
        J = [l for l, x in enumerate(caps) if x <= caps[b] and l != b]
        d = caps[a] + caps[b]
        v = max([caps[i] + caps[b] for i in I] + [caps[a] + caps[j] for j in J] + [0])
        assert d > max(caps)
        if width > 1 and v == d:
            tied.append(first)
        for j in range(width):
            generators.append(((a, I), (b, J), first if j else None, j != 0 and v == d))
            caps.append(min(d - 1, v) if j else d)
    assert len(tied) == 1
    return generators, caps


def controls(blocks, p):
    """Generate the ordered coefficients and values of the extra controls."""
    gates, caps = rows(blocks)
    X = nmod_poly([0, 1], p)
    state = 1
    coeffs = []
    values = [X]

    def draw():
        nonlocal state
        state = 48271 * state % 2147483647
        coeffs.append(state % p)
        return state % p

    def line(form):
        i, indices = form
        return sum((draw() * values[j] for j in indices), values[i])

    extra = {}
    for j, (a, b, old, adjust) in enumerate(gates, 1):
        v = line(a) * line(b)
        if old is not None:
            if adjust:
                top = caps[old]
                d = int(values[old][top])
                assert d
                extra[j] = int(v[top]) * pow(d, -1, p) % p
            v -= extra.get(j, 1) * values[old]
        assert v.degree() <= caps[j]
        values.append(v)
    out = sum((draw() * f for f in values), X - X)
    assert out.degree() == caps[-1]
    return coeffs, extra, int(out[caps[-1]])


def forward(blocks, p, coeff, extra):
    # Differentiate the full polynomial with the subtraction scalars free.
    gates, caps = rows(blocks)
    x = nmod_poly([0, 1], p)
    zero = 0 * x
    col = 0
    values = [(x, {})]
    forced = []

    def line(form):
        nonlocal col
        i, indices = form
        f, jac = values[i] if i is not None else (zero, {})
        jac = jac.copy()
        for old in indices:
            g, dg = values[old]
            f = f + coeff[col] * g
            for l, t in dg.items():
                jac[l] = jac.get(l, zero) + coeff[col] * t
            jac[col] = g
            col += 1
        return f, jac

    for idx, (left, right, sub, free) in enumerate(gates, 1):
        A, dA = line(left)
        B, dB = line(right)
        out = A * B
        d = {
            j: A * dB.get(j, zero) + B * dA.get(j, zero) for j in dA.keys() | dB.keys()
        }
        if sub is not None:
            q, dq = values[sub]
            lam = extra.get(idx, 1)
            out = out - lam * q
            for j, v in dq.items():
                d[j] = d.get(j, zero) - lam * v
            if free:
                d[len(coeff) + 1 + len(forced)] = -q
                forced.append((d, caps[sub]))
        assert out.degree() <= caps[idx]
        values.append((out, d))
    f, d = line((None, range(len(values))))
    assert col == len(coeff)
    d[col] = x**0
    dim = col + 1 + len(forced)
    height = max([caps[-1]] + [v.degree() for v in d.values()])
    # Keep every coefficient of the off-constraint derivatives.
    out = nmod_mat(
        [[int(d.get(i, zero)[j]) for i in range(dim)] for j in range(height + 1)], p
    )
    con = nmod_mat([[int(g.get(i, zero)[j]) for i in range(dim)] for g, j in forced], p)
    return f, out, con


def reverse(blocks, p, coeff, extra):
    gates, caps = rows(blocks)
    tape = []
    active = []
    count = 0

    def line(form):
        nonlocal count
        h, I = form
        parts = [(h, 1, None)]
        for j in I:
            parts.append((j, coeff[count], count))
            count += 1
        return parts

    for idx, (l, r, sub, free) in enumerate(gates, 1):
        tape.append(
            (
                line(l),
                line(r),
                sub,
                extra.get(idx, 1),
                len(coeff) + 1 + len(active) if free else None,
            )
        )
        if free:
            active.append((idx, caps[sub]))
    weight = coeff[count:]
    length = len(coeff) + 1 + len(active)
    output = []
    req = [[0] * length for _ in active]
    for x in range(caps[-1] + 1):
        values = [x]
        heads = []
        for l, r, sub, lam, _ in tape:
            a, b = (sum(values[j] * q for j, q, _ in part) % p for part in (l, r))
            values.append((a * b - (lam * values[sub] if sub is not None else 0)) % p)
            heads.append((a, b))

        def pull(adj, result, heads=heads, values=values):
            for idx in reversed(range(len(tape))):
                a, b = heads[idx]
                deriv = adj[idx + 1]
                if not deriv:
                    continue
                l, r, sub, lam, pos = tape[idx]
                if sub is not None:
                    adj[sub] = (adj[sub] - lam * deriv) % p
                    if pos is not None:
                        result[pos] = (-values[sub] * deriv) % p
                for part, other in ((l, b), (r, a)):
                    for j, q, h in part:
                        adj[j] = (adj[j] + q * other * deriv) % p
                        if h is not None:
                            result[h] = values[j] * other * deriv % p
            return result

        base = [0] * length
        base[count : count + len(values)] = values
        base[len(coeff)] = 1
        output.append(pull(weight.copy(), base))
        for i, (s, h) in enumerate(active):
            if x <= h:
                # [X^h]P from finite differences of the intermediate product P.
                adj = [0] * len(values)
                adj[s] = (
                    (-1) ** (h - x) * pow(factorial(x) * factorial(h - x), -1, p) % p
                )
                row = pull(adj, [0] * length)
                req[i] = [(a + b) % p for a, b in zip(req[i], row, strict=True)]
    return nmod_mat(output, p), nmod_mat(req, p)


def check(m, r, blocks, p):
    gates, caps = rows(blocks)
    assert len(gates) == m and caps[-1] == r and r < p
    weights, extra, lead = controls(blocks, p)
    f, A, B = forward(blocks, p, weights, extra)
    assert int(f[r]) == lead
    C, D = reverse(blocks, p, weights, extra)
    V = nmod_mat([[pow(x, j, p) for j in range(A.nrows())] for x in range(r + 1)], p)
    assert V * A == C and B == D
    cf = nmod_mat(A.tolist() + B.tolist(), p)
    ev = nmod_mat(C.tolist() + D.tolist(), p)
    assert cf.rank() == ev.rank() == r + 1 + len(extra)
    assert D.rank() == len(extra)
    print(
        "m",
        m,
        "r",
        r,
        "mod",
        p,
        "lead",
        lead,
        "constraints",
        len(extra),
        "joint rank",
        ev.rank(),
        "off-constraint degree",
        A.nrows() - 1,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for (m, r), blocks in WORDS.items():
        for p in (1009, 65537):
            check(m, r, blocks, p)
    print("Both extended differentials agree.")
