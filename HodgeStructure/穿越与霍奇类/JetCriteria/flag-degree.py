"""Exact Borel elimination for full flags of dimension at most six.
No packages are required. All pivots use Fraction. The final six-dimensional
family is kept with arbitrary nonzero coefficients on the indicated support.
"""
from fractions import Fraction as Q
from itertools import combinations


def reduce_basis(rows):
    """Sparse row echelon basis over Q."""
    piv = {}
    for r in rows:
        row = {k: Q(x) for k, x in r.items() if x}
        while row:
            idx = min(row)
            if idx not in piv:
                d = row[idx]
                piv[idx] = {k: x/d for k, x in row.items()}
                break
            d = row[idx]
            for k, x in piv[idx].items():
                v = row.get(k, 0) - d*x
                if v:
                    row[k] = v
                else:
                    row.pop(k, None)
    return piv


def normal(row, piv):
    """Take the residue on non-pivot coordinates."""
    r = {k: Q(x) for k, x in row.items() if x}
    for i, a in sorted(piv.items()):
        d = r.get(i, 0)
        if not d:
            continue
        for k, x in a.items():
            v = r.get(k, 0) - d*x
            if v:
                r[k] = v
            else:
                r.pop(k, None)
    return r


def square(A, n):
    return [[Q(int((i, j) in A)) for j in range(n)] for i in range(n)]


def times(X, Y):
    return [[sum(a*b for a, b in zip(row, col)) for col in zip(*Y)] for row in X]


def central(n, A):
    """Find quotient units E_ij induced by an upper triangular centralizer."""
    assert all(0 <= i < j < n for i, j in A)
    im = reduce_basis([{i: 1 for i, t in A if t == j} for j in range(n)])
    js = [i for i in range(n) if i not in im]
    edges = set()
    T = square(A, n)
    eqs = []
    for r in range(n):
        for c in range(n):
            row = {}
            for a, b in A:
                if b == c and r <= a:
                    row[r, a] = row.get((r, a), 0) + 1
                if a == r and b <= c:
                    row[b, c] = row.get((b, c), 0) - 1
            eqs.append(row)
    for i in js:
        for j in js:
            if i == j:
                continue
            rows = list(eqs)
            for b in js:
                maps = {a: normal({a: 1}, im) for a in range(b+1)}
                for a in js:
                    row = {(t, b): maps[t].get(a, 0) for t in range(b+1)}
                    row[n, n] = -int(a == i and b == j)
                    rows.append(row)
            piv = reduce_basis(rows)
            if (n, n) in piv:
                continue
            # Extract a solution, then verify it by independent matrix products.
            sol = {(n, n): Q(1)}
            for alpha in sorted(piv, reverse=True):
                sol[alpha] = -sum(c*sol.get(k, 0) for k, c in piv[alpha].items())
            X = [[sol.get((a, b), Q(0)) for b in range(n)] for a in range(n)]
            assert times(T, X) == times(X, T)
            assert all(X[a][b] == 0 for b in range(n) for a in range(b+1, n))
            for b in js:
                image = normal({t: X[t][b] for t in range(n)}, im)
                assert image == ({i: 1} if b == j else {})
            edges.add((i, j))
    return js, edges


def grading(n, A):
    """Find a diagonal grading by propagation on each connected component."""
    adj = [[] for _ in range(n)]
    for i, j in A:
        adj[j].append((i, 1))
        adj[i].append((j, -1))
    value, component = {}, {}
    for k in range(n):
        if k in component:
            continue
        value[k], component[k] = 0, k
        stack = [k]
        while stack:
            v = stack.pop()
            for u, delta in adj[v]:
                if u not in value:
                    value[u], component[u] = value[v] + delta, k
                    stack.append(u)
                assert value[u] == value[v] + delta, A
    assert all(value[i] - value[j] == 1 for i, j in A)
    return component, value


def check():
    assert __debug__, "Do not run with -O"
    charts = [()]
    family = []
    sizes = []
    for n in range(1, 6):
        prev, charts = charts, []
        for A in prev:
            js, edges = central(n, A)
            component, _ = grading(n, A)
            for size in range(len(js)+1):
                for S in combinations(js, size):
                    if any(i in S and j in S for i, j in edges):
                        continue
                    new = A + tuple((i, n) for i in S)
                    _, value = grading(n+1, new)
                    if len({component[i] for i in S}) < len(S):
                        assert n == 5
                        family.append(new)
                        print("family", new, "grading", value)
                    else:
                        charts.append(new)
        sizes.append((len(charts), len(family)))
        print("dimension", n+1, "unit charts / families", sizes[-1])
    assert sizes == [(2, 0), (5, 0), (16, 0), (61, 0), (274, 1)]


if __name__ == "__main__":
    check()
