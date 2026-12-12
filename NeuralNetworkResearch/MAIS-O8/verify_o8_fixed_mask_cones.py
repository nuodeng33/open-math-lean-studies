"""Exact cone checks for two reversing survivors at L=4. Use Python with -B."""
from collections import Counter
from itertools import combinations, product
from math import gcd

grid = [(1, p, c) for p in range(5) for c in range(1, 5) if p != c]
all_points = (1 << len(grid))-1
pos = sum(1 << i for i, (_, p, c) in enumerate(grid) if p < c)
neg = all_points ^ pos


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def cross(u, v):
    a, b, c = u
    d, e, f = v
    return b*f-c*e, c*d-a*f, a*e-b*d


def primitive(r):
    d = gcd(*r)
    if next(x for x in r if x) < 0:
        d = -d
    return tuple(x//d for x in r)


def bits(n):
    while n:
        b = n & -n
        yield b.bit_length()-1
        n ^= b


def masks():
    # A strict ordering of the grid by rp+sc changes only at a direction
    # orthogonal to a pairwise difference. Perturb each wall to both sides.
    results = {0}
    for (_, p, c), (_, q, e) in combinations(grid, 2):
        for t, sign in product((1, -1), repeat=2):
            a, b = t*(c-e), t*(q-p)
            u = (0, 64*a-sign*b, 64*b+sign*a)
            values = [dot(x, u) for x in grid]
            assert len(set(values)) == len(grid)
            cur = 0
            for i in sorted(range(len(grid)), key=values.__getitem__):
                cur |= 1 << i
                results.add(cur)
    return sorted(m for m in results if m & neg and m & pos)


def rays():
    # All possible six-dimensional extremal lines of the weak inequalities.
    lines = {primitive(cross(x, y)) for x, y in combinations(grid, 2)}
    zero = (0, 0, 0)
    result = set()
    for u in lines:
        result.update((u+zero, zero+u, u+u))
    for u, v in product(lines, repeat=2):
        for x in grid:
            a, b = dot(u, x), dot(v, x)
            if a == 0 or b == 0:
                continue
            r = tuple(b*i for i in u)
            t = tuple(a*i for i in v)
            sub = tuple(i-j for i, j in zip(r, t))
            # The prescribed directions are those of (U,V), (U,U-V)
            # or (V,U-V), respectively.
            result.add(primitive(r+t))
            result.add(primitive(r+sub))
            result.add(primitive(sub+r))
    return sorted(result)


def index_rays(lines):
    n = len(lines)*2
    size = (n+7)//8
    p = [[bytearray(size) for _ in grid] for _ in range(3)]
    q = [[bytearray(size) for _ in grid] for _ in range(3)]
    for k, r in enumerate(lines):
        slot, i = divmod(2*k, 8)
        a, b = 1 << i, 2 << i
        for idx, (_, u, v) in enumerate(grid):
            x = r[0]+r[1]*u+r[2]*v
            y = r[3]+r[4]*u+r[5]*v
            for j, val in enumerate((x, y, x-y)):
                if val > 0:
                    p[j][idx][slot] |= a
                    q[j][idx][slot] |= b
                elif val < 0:
                    p[j][idx][slot] |= b
                    q[j][idx][slot] |= a
    return [[int.from_bytes(r, "little") for r in rows] for rows in p+q]


def common(indices, sets, full):
    active = full
    for row, mask in zip(indices, sets):
        for i in bits(mask):
            active &= ~row[i]
            if not active:
                return 0
    return active


def lp(cs, n):
    # Solve an ordered list of affine inequalities. On violation, intersect
    # the earlier half-spaces with the new boundary by eliminating one
    # variable. The last coordinate is homogeneous denominator, always positive.
    y = (0,)*n + (1,)
    for k, c in enumerate(cs):
        if dot(c, y) >= 0:
            continue
        if not any(c[:n]):
            return None
        t = next(i for i in range(n) if c[i])
        h = abs(c[t])
        s = 1 if c[t] > 0 else -1
        r = c[:t]+c[t+1:]
        lower = []
        for a in cs[:k]:
            f = a[t]*s
            z = a[:t]+a[t+1:]
            lower.append(z if not f else tuple(h*v-f*w for v,w in zip(z, r)))
        u = lp(lower, n-1)
        if u is None:
            return None
        z = tuple(h*v for v in u)
        y = z[:t]+(-s*dot(r,u),)+z[t:]
    return y


def times(b, line):
    return tuple(b*y for y in line)


def merged(A,B,F,E,i):
    cs = []
    zero = (0,0,0)
    e = grid[i]
    for l, x in enumerate(grid):
        bit = 1<<l
        cs.append(times(1 if A&bit else -1, x)+zero+(-1,))
        cs.append(zero+times(1 if B&bit else -1, x)+(-1,))
        if E&bit:
            cs.append(zero+tuple(t-w for t,w in zip(x, e))+(0,))
        if A&bit:
            s = 1 if F&bit else -1
            t = -s if B&bit else 0
            cs.append(times(s,x)+tuple(t*g-r for g,r in zip(x,e))+(-1,))
    sol = lp(cs, 6)
    if sol is not None:
        assert all(dot(c,sol) >= 0 for c in cs)
    return sol is not None


def possible(A, B, F, p, q, full, stats):
    if (A & ~B & ~F) or (B & ~A) == 0:
        return 0
    stats["candidate"] += 1
    wrong = A & ~F
    bad = B & ~A & F
    E = B & ~A
    # Strong U, partner V, and U-V on the shared gates.
    plus = (A, B, A & B & F)
    minus = (all_points ^ A, all_points ^ B, wrong)
    cone = common(q+p, plus+minus, full)
    for row, mask in zip(p+q, plus+minus):
        # Sum rays to obtain simultaneous strictness.
        if any(not (cone & row[i]) for i in bits(mask)):
            return 1
    stats["strict"] += 1
    targets = 0
    for i in bits(wrong):
        targets |= p[1][i]
    if bad:
        cone2 = common([p[1]], [bad], cone)
        if not (cone2 & targets):
            return 2
    stats["wrong limit"] += 1
    shared = 0
    for i in bits(A & B):
        shared |= p[1][i]
    if not bad and not any(cone & shared & ~p[1][i] for i in bits(E)):
        return 3
    stats["combined"] += 1
    if not bad and not any(cone & shared & ~p[1][i] and merged(A,B,F,E,i)
                           for i in bits(E)):
        return 4
    stats["full"] += 1
    return 5


def main():
    masks4 = masks()
    lines = rays()
    print("mixed masks", len(masks4), "lines", len(lines))
    full = (1 << (2*len(lines)))-1
    index = index_rays(lines)
    stats = Counter()
    states = {(a, b, s): possible(a, b, s, index[:3], index[3:], full, stats)
              for a, b, s in product(masks4, masks4, (pos, neg))}
    assert len(masks4) == 133 and len(lines) == 99903
    expected = [(11339,13858), (7928,11490), (5617,7790),
                (4959,7274), (4830,7228)]
    print("stage, test-row/sign orientations, ordered row pairs")
    for stage in range(1, max(states.values())+1):
        count = sum(x >= stage for x in states.values())
        pairs = sum(any(states[i, j, s] >= stage for i, j in ((a, b), (b, a))
                        for s in (pos, neg))
                    for a, b in product(masks4, repeat=2))
        assert (count, pairs) == expected[stage-1]
        print(stage, count, pairs)
    assert max(states.values()) == len(expected)
    for a,b,stage in ((0x93,0x497,1), (0x81,0x493,2),
                      (0x1ff,0xed91,3), (0xdff,0x2dbf,4)):
        assert states[a,b,pos] == stage
        assert max(states[i,j,s] for i,j in ((a,b),(b,a))
                   for s in (pos,neg)) == stage


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
