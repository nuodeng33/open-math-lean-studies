"""Ball verification for REAL-SPECTRA-67, using adjoints of pivot reduction."""

import json
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

ctx.prec = 284


def adjoints(word, x, active):
    # At every step the earlier basis has the identity as its pivot submatrix.
    W = {1: arb_poly([0, 1])}
    tape = []
    pos = 0

    def operand(h):
        nonlocal pos
        f = W[h]
        terms = [(h, None)]
        for u, basis in W.items():
            if u < h:
                f = f + x[pos] * basis
                terms.append((u, pos))
                pos += 1
        return f, terms

    for a, b in word:
        r = a + b
        assert r > max(W)
        f, fl = operand(a)
        g, gl = operand(b)
        raw = f * g
        w = raw
        old = list(W)
        for d in old:
            w = w - raw[d] * W[d]
        assert w.degree() == r and w[r] == 1
        # On pivot rows, the exact answer is zero for all nearby parameters.
        for d in old:
            assert 0 in w[d]
            w[d] = 0
        W[r] = w
        tape.append((r, old, f, fl, g, gl, raw))
    assert pos == len(x)
    top = max(W)
    rows = [i for i in range(1, top) if i not in W]
    values = arb_mat([[W[top][i]] for i in rows])
    if active is None:
        return values

    def dot(A, B):
        return sum(
            (A[k] * B[k] for k in range(1, min(A.degree(), B.degree()) + 1)), arb(0)
        )

    J = []
    for out in rows:
        u = {d: arb_poly([]) for d in W}
        u[top] = arb_poly([0] * out + [1])
        gradient = [arb(0)] * pos
        for r, old, f, fl, g, gl, raw in reversed(tape):
            w = u[r]
            t = arb_poly(w.coeffs())
            for d in old:
                t[d] = w[d] - dot(w, W[d])
                u[d] = u[d] - raw[d] * w.truncate(d + 1)
            flip = arb_poly([t[i] for i in range(r, -1, -1)])
            for line, other in ((fl, g), (gl, f)):
                h = flip * other
                for d, k in line:
                    term = arb_poly([h[r - i] for i in range(d + 1)])
                    if k is None:
                        u[d] = u[d] + term
                    else:
                        gradient[k] = dot(term, W[d])
                        u[d] = u[d] + x[k] * term
        J.append([gradient[i] for i in active])
    return values, arb_mat(J)


def run(record):
    m, r, word, active, theta = record
    n = len(active)
    assert len(word) == m and sum(word[-1]) == r and n == r - m - 1
    x = [arb((z, -128)) for z in theta]
    y = adjoints(word, x, None)
    radii = arb((1, -80))
    box = [arb(z, radii) if i in active else z for i, z in enumerate(x)]
    _, D = adjoints(word, box, active)
    B = D.mid().inv().mid()
    step = B * y
    T = B * D
    for i in range(n):
        assert abs(step[i, 0]) < radii / 4
        assert sum(abs(T[i, j] - int(i == j)) for j in range(n)) < arb(1) / 4
    print("adjoint box", m, r, "size", n, "OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    records = json.loads(
        Path(__file__).with_name("real67.json").read_text(encoding="utf8")
    )
    assert len(records) == 19
    for row in records:
        run(row)
    print("PASS")
