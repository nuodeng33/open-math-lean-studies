"""Exact return cycles on three algebraic examples, plus the mixed-ray counts."""
from fractions import Fraction as Q
from functools import cmp_to_key

import sympy as sp

from verify_o8_switch_entropy import mixed_rows


def double_return(poly, low, high, a, b, lengths, *, shared_edge=False):
    z = sp.Symbol("z")
    f = sp.Poly(poly, z, domain=sp.QQ)
    low, high = sp.Rational(low), sp.Rational(high)
    assert f.is_irreducible and f.count_roots(low, high) == 1 and low > 1

    def reduce_expr(u):
        return sp.Poly(u, z, domain=sp.QQ).rem(f).as_expr()

    def cmp(u, v=0):
        diff = reduce_expr(u-v)
        if not diff:
            return 0
        g = sp.Poly(diff, z, domain=sp.QQ)
        # No rounding. The whole isolating interval must give a strict sign.
        assert g.count_roots(low, high) == 0
        return 1 if g.eval(low) > 0 else -1

    def orbit(first):
        x = first
        visited = [0]
        while cmp(x):
            assert x not in visited and len(visited) <= max(lengths)
            visited.append(x)
            x = reduce_expr(z*x+(a if cmp(x) < 0 else b))
        return visited

    left, right = orbit(a), orbit(b)
    l, r = len(left), len(right)
    assert (l, r) == lengths
    points = sorted(set(left+right), key=cmp_to_key(cmp))
    assert points[0] == b and points[-1] == a
    gaps = []
    for u, v in zip(points, points[1:]):
        shift = a if cmp(v) <= 0 else b
        p = points.index(reduce_expr(z*u+shift))
        q = points.index(reduce_expr(z*v+shift))
        assert p < q
        gaps.append((p, q-1))

    def cycle(nodes, side):
        idx = [points.index(x)-1+side for x in nodes]
        assert len(set(idx)) == len(idx)
        for p, q in zip(idx, idx[1:]+idx[:1]):
            assert 0 <= p < len(gaps) and gaps[p][1-side] == q
        return set(idx)

    common = cycle(left, 0) & cycle(right, 1)
    assert any(gaps[i][0] != gaps[i][1] for i in common)
    if shared_edge:
        assert any(gaps[i][0] == gaps[i][1] for i in common)
    slack = cmp(z**(l+r)-z**r-z**l)
    assert slack >= 0
    print("cycles", lengths, "common gaps", sorted(common), "equality", slack == 0)
    return slack


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    z = sp.Symbol("z")
    assert double_return(z**3-z-1, "1.324", "1.325", 1, -z, (2, 3)) == 0
    double_return(z**2-z-1, "1.618", "1.619", 1, -1, (3, 3))
    double_return(z**4-z**3-z**2-z+1, "1.722", "1.723", 1, -1,
                  (5, 5), shared_edge=True)
    assert 2*Q(1, 2)**2 < Q("0.9")**3
    total = 0
    for L, expected in enumerate((6, 16, 39, 63, 127, 179), start=5):
        rows = list(mixed_rows(L, geometric_only=True))
        ratios = [Q(ds[0], ds[3]) for _, _, ds, _ in rows]
        assert len(set((e, u) for e, u, _, _ in rows)) == len(rows) == expected
        assert min(ratios) > 0 and max(ratios) < 1
        total += len(rows)
        print("L", L, "mixed doubles", len(rows), "max D00/D11", max(ratios))
    print("PASS", total, "isolated rays with nonnegative limiting probe gate")
