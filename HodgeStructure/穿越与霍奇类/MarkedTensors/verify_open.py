"""Check the mod-two exterior-algebra identity for the open sixfold and the small matching rule.
No motivic or geometric comparison theorem is inferred by this file.
"""
from itertools import combinations, permutations, product
from math import prod


def mul(*terms):
    """Exterior product in characteristic two, represented by F2 sets of masks."""
    cur = {0}
    for term in terms:
        out = set()
        for a in cur:
            for b in term:
                if a & b == 0:
                    out.symmetric_difference_update({a | b})
        cur = out
    return cur


def add(*terms):
    total = set()
    for t in terms:
        total ^= t
    return total


def check_open():
    xs, ys, ss, ts = [[{1 << (4*i+j)} for i in range(3)] for j in range(4)]
    i3 = range(3)
    cycles = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]

    def g(i, j):
        return mul(xs[i], ys[j]) ^ mul(ys[i], xs[j])

    def r(i, j):
        return mul(xs[i], ts[j]) ^ mul(ys[i], ss[j])

    def l(i, j):
        return mul(ss[i], ts[j]) ^ mul(ts[i], ss[j])

    a = [mul(xs[i], ss[i]) for i in i3]
    b = [mul(ys[i], ts[i]) for i in i3]
    v = [mul(ys[i], ss[i]) for i in i3]
    p = [mul(xs[i], ys[i], ss[i], ts[i]) for i in i3]
    h = [r(i, i) for i in i3]
    H = add(*h)
    T = add(*p, *(mul(h[i], h[j]) for i, j in combinations(i3, 2)))
    F = add(*(mul(v[i], g(j, k), l(j, k)) for i, j, k in cycles))
    C = add(*p, mul(h[0], h[1]), *(mul(ss[i], ys[j], r(i, j)) for i, j, k in cycles))
    Z = mul(r(0, 2), r(2, 1), r(1, 0))
    assert F == add(*(mul(v[i], a[j], b[k]) for i, j, k in permutations(i3)))
    assert F == Z ^ mul(H, C) ^ mul(T, add(*v))
    assert mul(H, H) == set()
    lift_test = mul(h[0], a[1], b[2])
    assert mul(H, lift_test) == set()
    assert mul(F, lift_test) == {(1 << 12) - 1}

    def shear(poly):
        # Every pair (x,y) or (s,t) is sent to (x,y+x) resp. (s,t+s).
        images = [{1 << i} if i % 2 == 0 else {1 << i, 1 << (i - 1)} for i in range(12)]
        return add(*(mul(*(images[i] for i in range(12) if mask & (1 << i))) for mask in poly))

    assert shear(H) == H and shear(Z) == Z
    defect = shear(mul(H, F)) ^ mul(H, F)
    assert defect == add(*(mul(p[i], a[j], h[k]) for i, j, k in permutations(i3)))
    assert len(defect) == 12
    print("E^6: sixfold identity, primitive period, twelve-monomial obstruction OK")


def matching(items):
    if not items:
        yield ()
        return
    for i in range(1, len(items)):
        for m in matching(items[1:i] + items[i+1:]):
            yield ((items[0], items[i]),) + m


def depths(m):
    ans = []
    for k, (x, y) in enumerate(m):
        ans.append(max([ans[j]+1 for j, (a,b) in enumerate(m[:k]) if a < x < y < b]+[1]))
    return ans


def cost(m):
    return sum((j-i)**2 for i,j in m)


def check_matchings():
    for g,n in [(1,8),(2,8),(3,8),(2,10)]:
        allm = list(matching(tuple(range(n))))
        good = [m for m in allm if max(depths(m)) <= g]
        for m in good:
            with_labels = [0]*n
            for (i,j),depth in zip(m, depths(m)):
                with_labels[i] = depth
                with_labels[j] = -depth
            for other in allm:
                if other == m or cost(other)>cost(m):
                    continue
                assert any(with_labels[i] + with_labels[j] for i,j in other)
        print("g=%d, n=%d; %d/%d triangular pivots OK"%(g,n,len(good),len(allm)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    check_open()
    check_matchings()
