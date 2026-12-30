"""Check all trinary dual tables up to a=3, and longer two-arm examples."""
from itertools import combinations, product
from collections import Counter


def minimal_conflicts(a):
    vertices = [(e, j) for e in range(a) for j in range(1 << e)]
    index = {x: n for n, x in enumerate(vertices)}
    pairs = [(index[(e-1, j % (1 << (e-1)))], index[(e, j)])
             for e, j in vertices if e]
    tests = [x for x in product([-1, 0, 1], repeat=len(index))
             if all(abs(x[i]+x[j]) <= 1 for i, j in pairs)]
    modes = [(i,) for i in range(len(index))] + pairs
    bits = [sum(1 << b for b, t in enumerate(tests) if sum(t[i] for i in m) == sign)
            for m in modes for sign in (-1, 1)]
    all_tests = (1 << len(tests))-1

    def common(q):
        valid = all_tests
        for member in q:
            valid &= member
        return valid

    counts = {}
    for size in range(2, max(a+2, 4)):
        counts[size] = sum(not common(q) and all(common(q[:i]+q[i+1:])
                           for i in range(size)) for q in combinations(bits, size))
    assert counts[max(2, a)] and counts[max(2, a)+1] == 0
    print("a", a, "dual tests", len(tests), "minimal conflicts", counts)


def two_arms(a):
    m = 4 << a
    path = [(e, 0) for e in reversed(range(a))] + [(e, 1) for e in range(1, a-1)]
    assert len(path) == 2*a-2
    # Positive parent axis of a signed standard quartet.
    def cell(e, j):
        x = (pow(5, j, m) << (a-e-1)) % m
        return [x, (x+m//2) % m, (-2*x) % m, m//2]

    def simplify(raw):
        c = Counter(raw)
        for b in list(c):
            opposite = (-b) % m
            s = min(c[b], c[opposite]) if b != opposite else c[b]//2
            c[b] -= s
            c[opposite] -= s
        return sorted(c.elements())

    def fused(e):
        return simplify(cell(*path[e])+cell(*path[e+1]))

    left = [cell(*path[0])]+[fused(i) for i in range(1, len(path)-1, 2)]+[cell(*path[-1])]
    right = [fused(i) for i in range(0, len(path), 2)]
    assert len(left) == a and len(right) == a-1
    for s in left+right:
        assert len(s) == 4 and min(s) > 0
        assert all(sum((v*x) % m for x in s) == 2*m for v in range(1, m, 2))
    assert simplify(sum(left, [])) == simplify(sum(right, []))
    for omitted in range(a):
        def t(e):
            return int(e % 2 == int(e >= 2*omitted))
        marks = [t(0)] + [t(e)+t(e+1) for e in range(1, len(path)-1, 2)] + [t(len(path)-1)]
        assert marks == [int(i != omitted) for i in range(a)]
        assert all(t(e)+t(e+1) <= 1 for e in range(len(path)-1))
    if a <= 4:
        print("degree", m, "input", left, "repacked", right)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for a in range(1, 4):
        minimal_conflicts(a)
    for a in range(2, 11):
        two_arms(a)
    print("checks passed")
