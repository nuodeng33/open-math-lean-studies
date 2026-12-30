"""Finite arithmetic checks for the fixed degree statements. Python standard library."""

from itertools import combinations, product
from math import gcd, prod


def factor(n):
    ans = {}
    l = 2
    while l * l <= n:
        while n % l == 0:
            ans[l] = ans.get(l, 0) + 1
            n //= l
        l += 1
    if n > 1:
        ans[n] = 1
    return ans


def count_formula(dims, p):
    result = 0 if p == 2 else 1
    f = 0 if p == 2 else 1
    for j in range(1, max(dims) + 1):
        exponent = sum(min(a, j) for a in dims)
        new = p**exponent
        if p == 2:
            new = 0 if min(dims) > j else new // 2
        phi = (p - 1) * p**(j - 1)
        assert (new - f) % phi == 0
        result += (new - f) // phi
        f = new
    return result


def count_direct(dims, p):
    # A generated subgroup is enumerated by all unit multiples of a character.
    moduli = [p**a for a in dims]
    seen, count = set(), 0
    for g in product(*(range(m) for m in moduli)):
        if g in seen or (p == 2 and sum(g) % 2 == 0):
            continue
        count += 1
        order = max(m // gcd(m, x) for x, m in zip(g, moduli))
        for k in range(1, order + 1):
            if gcd(k, order) == 1:
                seen.add(tuple(x * k % m for x, m in zip(g, moduli)))
    return count


def counts(D):
    primes = factor(D)
    assert D > 1 and D % 2 == 1 and set(primes.values()) == {1}
    data = [factor(l - 1) for l in primes]
    ans = {}
    for p in set().union(*data):
        dims = [v.get(p, 0) for v in data]
        ans[p] = count_formula(dims, p)
        assert ans[p] == count_direct(dims, p)
    return ans[2], max([1] + [e for p, e in ans.items() if p != 2])


def smith_p(rows, p, b):
    """Smith valuations modulo p^(b+1). Every pivot divides the remaining matrix."""
    mod = p**(b+1)
    rows = [[x % mod for x in r] for r in rows]
    out = []
    while rows and rows[0]:
        best = mod
        for i, row in enumerate(rows):
            for j, x in enumerate(row):
                d = gcd(x, mod)
                if d < best:
                    best, pos = d, (i, j)
                if d == 1:
                    break
            if best == 1:
                break
        assert best < mod
        i, j = pos
        out.append(best)
        pivot = rows.pop(i)
        unit = pow(pivot[j] // best, -1, mod)
        pivot = [(x * unit) % mod for x in pivot]
        assert pivot.pop(j) == best
        for row in rows:
            c = row.pop(j)
            assert c % best == 0
            if c:
                row[:] = [(x - (c // best) * y) % mod for x, y in zip(row, pivot)]
    return sorted(x for x in out if x != 1)


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x * y
    return out


def branch_products(p, b):
    n = p**b
    fs = [[-1, 1]]
    for j in range(b):
        fs.append([int(i % (p**j) == 0) for i in range((p-1)*p**j+1)])
    for r in range(1, b+1):
        rows = []
        for chosen in combinations(fs, r):
            poly = [1]
            for f in chosen:
                poly = mul(poly, f)
            poly.extend([0] * (n - len(poly)))
            assert len(poly) == n
            rows.extend(poly[i:] + poly[:i] for i in range(n))
        sizes = [p**(r-j) for j in range(r)
                 for _ in range(1 if j == 0 else p**j - p**(j-1))]
        assert smith_p(rows, p, b) == sorted(sizes)
    print("Branch products checked at p =", p, "b =", b)


def poly_add(a, b):
    c = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        c[i] += x
    for i, x in enumerate(b):
        c[i] += x
    return c


def poly_pow(p, n):
    result = [1]
    for _ in range(n):
        result = mul(result, p)
    return result


def monic_div(a, b):
    p = list(a)
    out = [0] * (len(a) - len(b) + 1)
    assert b[-1] == 1
    for i in reversed(range(len(out))):
        out[i] = p[i+len(b)-1]
        for j, y in enumerate(b):
            p[i+j] -= out[i] * y
    assert not any(p)
    return out


def example487():
    assert factor(487) == {487: 1}
    # (1+y) Phi_{3^j}(1+y) = F A_j - y^2
    T, F = [1, 1], [3, 3, 1]
    A = []
    for j in range(2, 6):
        z = poly_pow(T, 3**(j - 1))
        phi = poly_add([1], poly_add(z, mul(z, z)))
        A.append(monic_div(poly_add(mul(T, phi), [0, 0, 1]), F))
    expanded = [0]
    for eps in product([0, 1], repeat=4):
        i = sum(eps)
        term = [0] * (9 - 2*i) + [(-1)**(4-i)]
        assert i+1 + (9 - 2*i)//3 >= 4
        term = mul(term, poly_pow(F, i+1))
        for bit, v in zip(eps, A):
            if bit:
                term = mul(term, v)
        expanded = poly_add(expanded, term)
    assert expanded == mul(poly_pow(T, 4), poly_add(poly_pow(T, 243), [-1]))
    print("Degree 487: integral polynomial certificate after multiplying by T^4 verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O for the checks.")
    examples = {15:(3,1), 21:(2,2), 65:(4,2), 85:(8,1), 91:(3,5), 105:(6,2)}
    for n, expected in examples.items():
        assert counts(n) == expected
    values = [i for i in range(3, 502, 2) if all(v == 1 for v in factor(i).values())]
    for n in values:
        counts(n)
    print("Character counts cross-checked at", len(values), "odd squarefree degrees.")
    for case in [(3, 1), (3, 2), (3, 3), (3, 4), (5, 2), (7, 2)]:
        branch_products(*case)
    example487()
