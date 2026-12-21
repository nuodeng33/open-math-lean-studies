"""Independent forward check of the four modular Jacobian certificates.

Run from general-degree with python-flint. All propagation is in F_101[x].
We compare the entire tangent map obtained by forward product rules with
the reverse list and use a separate matrix rank implementation.
"""
from flint import nmod_mat, nmod_poly
from khan_border import CHARTS, jacobian

P = 101
zero = nmod_poly([], P)
one = nmod_poly([1], P)
x = nmod_poly([0, 1], P)


def check(m, r, chart):
    k = sum(abs(u)+abs(v) for u, v in chart)
    seed = 11
    random = []
    for _ in range(k+m+1):
        seed = (97*seed + 23) % 1009
        random.append(seed % 7 - 3)

    base = [x]
    jac = [[zero]*k]
    cursor, positions = 0, []

    def factor(j):
        nonlocal cursor
        f = base[j] if j >= 0 else base[6]-base[5]
        deriv = jac[j][:] if j >= 0 else [a-b for a, b in zip(jac[6], jac[5])]
        for i in range(abs(j)):
            c = random[cursor]
            f += base[i]*c
            deriv = [a+b*c for a, b in zip(deriv, jac[i])]
            deriv[cursor] += base[i]
            cursor += 1
        return f, deriv

    for a, b in chart:
        start = cursor
        f, df = factor(a)
        g, dg = factor(b)
        positions = list(range(start, cursor))+positions
        base.append(f*g)
        jac.append([f*z+g*y for y, z in zip(df, dg)])
    assert cursor == k and len(base) == m+1
    out = sum((random[k+i]*base[i] for i in range(m+1)), zero)
    cols = [one, *base]
    for j in positions:
        cols.append(sum((random[k+i]*jac[i][j] for i in range(m+1)), zero))
    assert all(f.degree() <= r for f in cols)
    other = jacobian(chart, 11)
    assert len(other) == len(cols)
    assert all(nmod_poly(v, P) == f for v, f in zip(other, cols))
    mat = nmod_mat([[int(f[i]) for i in range(r+1)] for f in cols], P)
    assert mat.rank() == r+1
    print(f"m={m}, r={r}, degree mod 101={out.degree()}, "
          f"identical columns={len(cols)}, rank={mat.rank()}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for (m, r), chart in CHARTS.items():
        check(m, r, chart)
