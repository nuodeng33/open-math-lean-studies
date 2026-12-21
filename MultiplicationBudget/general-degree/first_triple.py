"""Linear recovery of the first triple in the degree-128 family.

Called from real_layers.single_head with Q before truncation and
ker after dropping its final zero row and column.
The domain and general-position promises are the same as for profile().
"""

from itertools import combinations

import sympy as s

from parallel_counts import signs

t, v = s.symbols("t v")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def cubic_maps(Q, ker):
    # U = E + <H,T,P>, with dim E = 3, and Q has affine entries.
    require(Q.shape == (6, 6) and Q[-1, -1] == 1, "need monic triple")
    C = s.Matrix.hstack(*(M[:, -2:] for M in ker))
    require(C[3:, :].is_zero_matrix, "moving top square")
    ws = C[:3, :].T.nullspace()
    require(len(ws) == 1, "expected two independent lower factors")
    Z = (ws[0].T * Q[:3, -3:]).col_join(Q[-3:, -3:])
    high = [t**3, t**2 * v, t * v**2, v**3]
    low = [1, t, v, t**2, t * v, v**2]
    basis = high + low
    rows = []
    for i in range(4):
        f = s.Poly(
            Z.extract([j for j in range(4) if j != i], range(3)).det(),
            t,
            v,
            domain=s.QQ,
        )
        rows.append([f.coeff_monomial(m) for m in basis])
    R = s.Matrix(rows)
    B = R[:, :4]
    require(B.det(), "cubic leading rows not invertible")
    rules = (-B.inv() * R[:, 4:]).col_join(s.eye(6))
    Mt, Mv = [
        rules.extract([basis.index(u * m) for m in low], range(6)) for u in (t, v)
    ]
    return Mt, Mv, B.det()


def quintic_rules(Mt, Mv, den, num):
    # At each true point den*lambda=num, so the following minors vanish.
    # Products of matrices are always taken in one fixed order.
    rows = s.zeros(0, 6)
    cache = {}

    def monomial(i, j):
        if (i, j) not in cache:
            cache[i, j] = (Mt**i * Mv**j)[:1, :]
        return cache[i, j]

    for i, j in combinations(range(len(den)), 2):
        f = s.Poly(den[i] * num[j] - den[j] * num[i], t, v, domain=s.QQ)
        if f.is_zero:
            continue
        require(f.total_degree() <= 5, "expected a quintic")
        z = sum((a * monomial(*ij) for ij, a in f.terms()), s.zeros(1, 6))
        rows = rows.col_join(z).col_join(z * Mt).col_join(z * Mv)
        piv = rows[:, 3:].T.rref()[1]
        rows = rows.extract(piv, range(6))
        if len(piv) == 3:
            return -rows[:, 3:].inv() * rows[:, :3]
    raise ValueError("missing three quadratic reductions")


def first_count(Q, ker, p, den, num):
    Mt, Mv, _ = cubic_maps(Q, ker)
    rules = s.eye(3).col_join(quintic_rules(Mt, Mv, den, num))
    A = rules.extract([1, 3, 4], range(3))
    B = rules.extract([2, 4, 5], range(3))
    # Avoid the at most three pair collisions of t + c*v.
    for c in range(4):
        T = A + c * B
        f = s.Poly(T.charpoly(t).as_expr(), t, domain=s.QQ)
        if f.is_sqf:
            break
    else:
        raise ValueError("no separating projection")
    e = s.eye(3)[:1, :]
    L = e.col_join(e * T).col_join(e * T * T)
    require(L.det(), "singular spectral coordinates")
    one, u, w = L.inv() * s.Matrix([1, t, t**2])
    require(one == 1, "nonaffine spectral coordinates")

    def evaluate(h):
        return s.Poly(s.sympify(h).xreplace({t: u, v: w}), t, domain=s.QQ).rem(f)

    guard = f
    for d in den:
        guard = guard.gcd(evaluate(d))
        if guard.degree() == 0:
            break
    require(guard.degree() == 0, "lost a common shift")
    return signs(f, evaluate(p))[1]
