"""The two open fixed families of B-EXCHANGE (17), in six variables.

The model uses only additions, multiplications and division by 2 and 3.
Use fmpq_mpoly with independent labels for Newton supports, nmod_mpoly
with the stated integer labels for the lower certificates.
"""

from flint import fmpq_mpoly_ctx, nmod_mpoly_ctx


NAMES = ("A", "B", "e", "r", "b", "z")
HIGH = (15, *range(17, 31))
LOW = (3, *range(5, 15), 16)
SAMPLE = dict(zip(HIGH, (15, 4, 36, 32, 29, 18, 14, 12, 55, 5, 4, 12, 28, 30, 65)))
PRIME = 65521


def add(*polys):
    result = {}
    for f in polys:
        for i, c in f.items():
            if c:
                result[i] = result.get(i, 0) + c
    return result


def scale(a, f):
    return {i: a * c for i, c in f.items() if c}


def mul(*polys):
    result = {0: 1}
    for f in polys:
        result = add(*({i + j: x * y for j, y in f.items() if y}
                       for i, x in result.items() if x))
    return result


def sub(f, g):
    return add(f, scale(-1, g))


def at(f, i):
    return f.get(i, 0)


def pi(f, d):
    return tuple(at(f, i) - at(f, 8) * at(d, i) for i in (6, 5, 3))


def root(y, d, half):
    """The Laurent root T of D T² = Y, down to T[-5] inclusive."""
    square = {0: 1}
    t = {0: 1}
    for j in range(1, 18):
        c = at(y, 32 - j) - sum(at(d, 8 - i) * square[j - i]
                                for i in range(1, min(j, 8) + 1))
        t[j] = half * (c - sum(t[i] * t[j - i] for i in range(1, j)))
        square[j] = c
    return {12 - j: a for j, a in t.items()}


def equations(axis, y, args):
    """axis=1 is X, axis=2 is S. b and z denote b and lambda in the note."""
    assert axis in (1, 2)
    one = y[32]
    half, third = one / 2, one / 3
    A, B, e, r, b, z = args
    k = (y[30] - 3 * A) * half
    l = (y[29] - 3 * B) * half
    chi = ((5 * A * B - A * y[29] - B * y[30]) * half
           + y[27] * third - y[30] * y[29] * half * third)
    u, v = 2 * k - A, 2 * l - B
    h = chi - A * l - B * k + 2 * k * l
    L = {4: one, 2: k, 1: l}
    D = {8: one, 6: A, 5: B, 4: e, 3: chi}
    t0 = root(y, D, half)
    a = at(t0, 8) - at(mul(D, L), 8)
    if axis == 2:
        r6 = -k * r * r + 2 * (b - a) * r
        r5 = -l * r * r
        xi = 2 * b - a + r * r
        w = -l
    else:
        r6 = r * r
        r5 = 2 * (b - a) * r
        xi = 2 * b - a
        w = one
    La = add(L, {0: a})
    for i, target in ((2, r6), (1, r5)):
        D[i] = 2 * third * (at(t0, i + 4) - at(mul(D, La), i + 4) - target)

    t = root(y, D, half)
    R = sub({i: x for i, x in t.items() if i > 0}, mul(D, La))
    assert all(not at(R, i) for i in range(7, 13))
    assert at(R, 6) == r6 and at(R, 5) == r5
    off = r5 if axis == 2 else r6
    assert off == w * r * r
    P = at(R, 3) + (l - B) * r6 + (k - A) * r5 + 2 * r * off
    p = add(L, {axis: 2 * r, 0: xi})
    F = sub(mul(R, p), mul(D, {2: r6, 1: r5}))
    assert all(not at(F, i) for i in (9, 10)) and at(F, 7) == P
    f, g, j = pi(F, D)
    phi, mu = (g - v * z, f - u * z) if axis == 2 else (f - u * z, g - v * z)
    psi = j - (2 * k * l - chi) * z - (l if axis == 2 else k) * mu
    off_eq = at(t, -1 - axis) - z * off + third * mu * r * w
    G = at(mul(t, add(L, {axis: 2 * r})), -1)
    aux = dict(k=k, l=l, h=h, hp=h + 2 * r * (v if axis == 2 else u),
               xi=xi, mu=mu, D=D, a=a, R=R)
    return (P, at(t, -1), phi, psi, off_eq, G), aux


def model(axis, symbolic=False, shift=0, new_b=False):
    """Use shift=4 for the X bound, new_b=True and shifts 0,3,4 for S."""
    if symbolic:
        ctx = fmpq_mpoly_ctx.get(NAMES + tuple(f"y{i}" for i in HIGH))
        y = dict(zip(HIGH, ctx.gens()[6:]))
    else:
        ctx = nmod_mpoly_ctx.get(NAMES, PRIME)
        y = {i: ctx.constant(a) for i, a in SAMPLE.items()}
    y[32] = ctx.constant(1)
    args = list(ctx.gens()[:6])
    if shift:
        if axis == 2:
            args[1] += y[29] / shift
        else:
            args[0] += y[30] / shift
    if new_b:
        assert axis == 2
        _, data = equations(axis, y, args)
        args[4] += data["a"] + data["k"] * args[3] / 2
    return equations(axis, y, args)


def supports():
    """Return the four exact support sets used for the mixed volume bounds."""
    q, _ = model(1, symbolic=True, shift=4)
    yield "x", [{tuple(map(int, m[:6])) for m in p.monoms()} for p in q]
    base = {}
    for idx, shift in enumerate((0, 3, 4)):
        q, _ = model(2, symbolic=True, shift=shift, new_b=True)
        family = []
        for j, p in enumerate(q):
            proj = {}
            for m in p.monoms():
                key = tuple(map(int, (m[0], *m[2:6])))
                proj.setdefault(key, set()).add(int(m[1]))
            if idx == 0:
                base[j] = {key: [max(exps), 0] for key, exps in proj.items()}
            assert base[j].keys() == proj.keys()
            block = set()
            for key, exps in proj.items():
                degree = max(exps)
                start = min(exps) if shift else 0
                assert base[j][key][0] == degree
                base[j][key][1] += start
                assert base[j][key][1] <= degree
                for i in range(start, degree + 1):
                    block.add((key[0], i, *key[1:]))
            family.append(block)
        yield f"s{idx}", family
