"""Finite B13 centers. Compute the monic characteristic-zero basis first."""

from functools import cache
from itertools import combinations, product

import sympy as S
from flint import nmod_mat
from reduction import A, c, d, h, k, r, top


def standard(vs):
    lim = [
        min(v[i] for v in vs if sum(v) == v[i] and v[i] > 0) for i in range(len(vs[0]))
    ]
    return [
        e
        for e in product(*(range(k) for k in lim))
        if all(any(x < y for x, y in zip(e, v)) for v in vs)
    ]


def reduceM(gg, X, p=1000003):
    gs = {}
    for g in gg:
        L, *tail = S.Poly(g, *X, domain=S.QQ).terms(order="grevlex")
        assert L[1] == 1
        gs[L[0]] = [(v, (-int(c.p) * pow(int(c.q), -1, p)) % p) for v, c in tail]
    bas = standard(list(gs))
    n = len(bas)
    assert n == 135
    print("degree", n, flush=True)
    look = {v: i for i, v in enumerate(bas)}

    @cache
    def red(v):
        if v in look:
            return {look[v]: 1}
        for u, rel in gs.items():
            if all(x >= y for x, y in zip(v, u)):
                load = [x - y for x, y in zip(v, u)]
                ans = {}
                for e, coef in rel:
                    for key, q in red(tuple(x + y for x, y in zip(load, e))).items():
                        ans[key] = ans.get(key, 0) + coef * q
                return {j: t % p for j, t in ans.items() if t % p}
        raise RuntimeError(v)

    def matrix(i):
        mtx = nmod_mat(n, n, p)
        for col, exp in enumerate(bas):
            v = list(exp)
            v[i] += 1
            for j, coef in red(tuple(v)).items():
                mtx[j, col] = coef
        return mtx

    ms = list(map(matrix, range(len(X))))
    pol = ms[-1].charpoly()
    assert pol.gcd(pol.derivative()).degree() == 0
    print("simple d spectrum", n, flush=True)
    for f, mat in zip((*X, X[0] + X[1]), [*ms, ms[0] + ms[1]]):
        assert mat.det()
        print(f, mat.det(), flush=True)
    return ms


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert S.isprime(1000003)

    def basis(polys, X):
        return list(S.groebner(polys, *X, order="grevlex", domain=S.QQ))

    den = 3 * c**2 + 4 * c * h + h**2 - 15 * c / 2 - 4 * h + S.Rational(35, 16)
    for spec, X, want, no_D in [
        ({A: 0, d: 0, r: 0, c: 1}, (k, h), [h**2 + 4 * h + 3, k], [1]),
        ({A: 0, d: 0, r: 1}, (k, h, c), [1], [1]),
        ({A: 0, d: 1}, (k, h, r, c), [den, k, r], [den.subs(h, 0) / 3, r]),
        ({A: 1}, (k, h, r, c, d), None, [1]),
    ]:
        pol = [S.expand(q.subs(spec)) for q in top]
        print(spec, flush=True)
        assert (
            basis([g.subs({h: 0, k: 0}) for j, g in enumerate(pol) if j != 3], X)
            == no_D
        )
        if want is not None:
            assert basis(pol, X) == want
        else:
            # Rescaling by 2**48 agrees with the integer input convention.
            gb = basis([2**48 * g for g in pol], X)
            assert len(gb) == 78
            reduceM(gb, X)
    J = (
        S.Matrix([top[i] for i in (0, 2, 3, 4)])
        .jacobian([A, r, k])
        .subs({A: 0, r: 0, k: 0})
    )
    minors = [J[list(ij), :].det().subs(d, 1) for ij in combinations(range(4), 3)]
    assert basis([den, *minors], (c, h)) == [1]
    assert J.subs({d: 0, c: 1, h: -3}).rank() == 3
    assert J.subs({d: 0, c: 1, h: -1}).rank() == 2
    print("normal ranks verified")


if __name__ == "__main__":
    check()
