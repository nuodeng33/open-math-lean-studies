"""Finite checks for notes 243-251. Standard library only, Python 3.10+.

These tests cover the Fourier identities, examples, and integral minors.
They cannot verify the geometric arguments about cycles, resolution, or links.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import factorial, gcd, lcm, prod

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def generated_types(leaves):
    # Prime refinements only. This count does not classify arbitrary covers.
    rows = [set() for _ in range(leaves + 1)]
    rows[1].add((1,))
    for k in range(1, leaves):
        for row in rows[k]:
            for a in set(row):
                for p in (2, 3, 5, 7):
                    h = k + p - 1
                    if h <= leaves:
                        t = list(row)
                        t.remove(a)
                        rows[h].add(tuple(sorted(t + [a * p] * p)))
    return sorted(rows[leaves])


def support_bitset(d, p, a):
    return sum(1 << i for i in range(a, d, p))


def count_covers(mods):
    """Labelled, up to common translation. No refinement assumption."""
    d = lcm(*mods)
    lengths = Counter(mods)
    assert sum(d // p for p in mods) == d
    if d == 1:
        return 1
    # Fix one of the largest moduli at residue zero, with a distinguished label.
    last = mods[-1]
    assert max(mods) == last and d % last == 0
    lengths[last] -= 1
    if lengths[last] == 0:
        del lengths[last]
    if d in lengths:
        singles = lengths.pop(d)
    else:
        singles = 0
    occurrences = sorted(lengths.items())
    slots = {p: [support_bitset(d, p, a) for a in range(p)] for p in lengths}

    @lru_cache(None)
    def solve(i, occupied):
        if i == len(occurrences):
            assert d - occupied.bit_count() == singles
            return factorial(singles)
        p, r = occurrences[i]
        free = [mask for mask in slots[p] if not (mask & occupied)]
        if len(free) < r:
            return 0
        from itertools import combinations
        return factorial(r)*sum(solve(i+1, occupied | sum(seq))
                                for seq in combinations(free, r))

    ans = solve(0, support_bitset(d, last, 0))
    assert ans % (d // last) == 0
    return ans // (d // last)


def square_free_grid(p, q, rows, columns):
    """Even rows, odd columns, both parities at missing row-column crossings."""
    d = 2*p*q
    assert p % 2 and q % 2 and gcd(p, q) == 1
    assert rows and columns and (len(rows) < p) and (len(columns) < q)
    classes = [(2*p, i) for i in range(0, 2*p, 2) if i % p in rows]
    classes += [(2*q, i) for i in range(1, 2*q, 2) if i % q in columns]
    classes += [(p*q, i) for i in range(p*q)
                if i % p not in rows and i % q not in columns]
    used = {j for h, a in classes for j in range(a, d, h)}
    classes += [(d, i) for i in range(d) if i not in used]
    assert len(classes) % 2 == 1
    assert gcd(*(h for h, a in classes)) == 1  # Beyond the first common split
    return classes


def prime(r):
    return r >= 2 and all(r % a for a in range(2, int(r**0.5)+1))


def root(d):
    # A primitive d-th root for a small exact arithmetic specialization.
    p = 1 + d
    while not prime(p):
        p += d
    for a in range(2, p):
        if pow(a, d, p) == 1 and all(pow(a, k, p) != 1 for k in range(1, d)):
            return p, a
    raise AssertionError("root missing")


def det(A, p):
    B = [row[:] for row in A]
    value = 1
    for i in range(len(B)):
        j = next((j for j in range(i, len(B)) if B[j][i] % p), None)
        if j is None:
            return 0
        if i != j:
            B[i], B[j] = B[j], B[i]
            value = -value
        v = B[i][i] % p
        value = value*v % p
        for j in range(i+1, len(B)):
            t = B[j][i]*pow(v, -1, p) % p
            for k in range(i, len(B)):
                B[j][k] = (B[j][k]-t*B[i][k]) % p
    return value % p


def dft_det(order, a, p):
    A = [[pow(a, (i*j) % order, p) for j in range(order)] for i in range(order)]
    B = [[pow(a, (-i*j) % order, p) for j in range(order)] for i in range(order)]
    u = det(A, p)
    assert u*det(B, p) % p == pow(order, order, p) and u != 0
    return u


def sign(pi):
    return (-1)**sum(u > v for i, u in enumerate(pi) for v in pi[i+1:])

def check_case(classes):
    """Check the residue, sign and coefficient identities, and two counts."""
    d = lcm(*(p for p, _ in classes))
    m = len(classes)
    n = (m-1)//2
    w = [d//p for p, _ in classes]
    rho = sum(v % 2 == 0 for v in w)
    assert m == 2*n+1 and sum(w) == d
    assert (d+rho) % 2 == 1
    assert 2*sum(v//2 for v in w) == d+rho-m
    assert (d*(d-1)//2 + rho*d//2) % d == 0
    R = [a+h*p for (p, a), v in zip(classes, w) for h in range(v)]
    assert sorted(R) == list(range(d))
    b = [v*a for (_, a), v in zip(classes, w)]
    for s in range(d):
        assert sum(1 + (h+s*v-1) % d for h, v in zip(b, w)) == (n+1)*d
    field, z = root(d)
    large = dft_det(d, pow(z, -1, field), field)*sign(R) % field
    assert large == det([[pow(z, (-u*j) % d, field) for j in range(d)]
                         for u in R], field)
    coeff = 1
    offset = 0
    beta_total = 0
    for (p, a), v in zip(classes, w):
        Rv = [a+j*p for j in range(v)]
        # The exponent of beta is computed in consecutive blocks only.
        beta = sum(range(offset, offset+v)) % d
        offset += v
        beta_total += beta
        assert (beta*p - (d//2 if v % 2 == 0 else 0)) % d == 0
        assert (sum(Rv)+(d//2 if v % 2 == 0 else 0)-v*a) % d == 0
        h = pow(z, p, field)
        delta = dft_det(v, h, field)
        # Independent permutation expansion, including the possible lift count.
        vandermonde = sum(sign(pi)*pow(h, sum(j*u for j,u in enumerate(pi)), field)
                          for pi in permutations(range(v))) % field
        assert delta == vandermonde
        group_term = pow(z, beta*a, field)*pow(p, v-1, field)*delta % field
        if v <= 4 and (factorial(v)*p**(v-1) < 200000):
            # Sum all admissible lifts in this block without a determinant.
            direct = count = 0
            for pi in permutations(range(v)):
                for lifts in product(range(p), repeat=v-1):
                    r = [u+v*t for u,t in zip(pi, lifts)]
                    r.append((beta-sum(r)) % d)
                    assert r[-1] % v == pi[-1]
                    direct += sign(pi)*pow(z, sum(a*b for a,b in zip(r,Rv)), field)
                    count += 1
            assert count == factorial(v)*p**(v-1)
            assert direct % field == group_term
        coeff = coeff*group_term % field
    assert (beta_total-d*(d-1)//2) % d == 0
    assert coeff != 0 and (large*coeff) % field
    total = count_covers(tuple(sorted(p for p, _ in classes)))
    # The following cases all have three pairwise coprime axes.
    # There are r full even rows, c full odd columns, a rectangle of
    # two-parity cells, and all other positions are singletons.
    mods = sorted(set(p for p, _ in classes))
    assert len(mods) == 4 and mods[0]*mods[1] == 2*d
    P, Q = mods[0]//2, mods[1]//2
    counts = Counter(p for p,a in classes)
    r, c, k, singles = (counts[p] for p in mods)
    assert k == (P-r)*(Q-c)
    explicit = (2*prod(range(P-r+1, P+1))*prod(range(Q-c+1,Q+1))
                *factorial(k)*factorial(singles))
    assert explicit == d*total
    print(f"d={d} slots={m} extras={rho} fiber={sum(v//2 for v in w)} "
          f"characters={total} prime={field} root={z} grouped={coeff} raw={large*coeff%field}")


def equal_weight_minor(d):
    r = d-1
    rows = list(product(*(range(r-i) for i in range(r))))
    rows.sort(key=lambda x: x[::-1])
    assert len(rows) == factorial(r)
    a = tuple(range(r-1,-1,-1))
    for i, u in enumerate(rows):
        for j, v in enumerate(rows[i:], start=i):
            z = [(x+y-w)%d for x,y,w in zip(u,a,v)]
            coords = [(x+sum(z))%d for x in z]+[0]
            assert len(set(coords)) == d if j == i else len(set(coords)) < d
    print(f"d={d} translated minor={len(rows)} unit diagonal and strict triangle checked")


def main():
    for k, expected in [(5,(10,61,16)),(7,(60,2425,64))]:
        rows = generated_types(k)
        stats = (len(rows),sum(count_covers(row) for row in rows),
                 max(lcm(*row) for row in rows))
        assert stats == expected
        print(f"prime-split types at {k} slots: families, total, max degree = {stats}")
    check_case(square_free_grid(3,5,{0,2},{0,1,2,3}))
    check_case(square_free_grid(3,5,{0,2},{1,3}))
    check_case(square_free_grid(5,7,{0,2},{0,1,2,3}))
    for d in [5,7]:
        equal_weight_minor(d)
    print("PASS: finite tests only. No geometry inferred from modular evaluations.")


if __name__ == "__main__":
    main()
