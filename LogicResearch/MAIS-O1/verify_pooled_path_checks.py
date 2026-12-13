"""Finite arithmetic and scheduling checks for POOLED-PATH-CHECKS.md.

These tests use exact Python integers and standard-library tools. The
rectangular kernels are schoolbook, without a speed or PA claim.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from random import Random

from verify_first_difference_bands import Grammar, discrepancy, formulas


rng = Random(108007)
stats = Counter()


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def transpose(matrix):
    return [list(col) for col in zip(*matrix, strict=True)]


def matvec(matrix, vector):
    return [dot(row, vector) for row in matrix]


def matmul(a, b):
    columns = transpose(b)
    return [[dot(row, col) for col in columns] for row in a]


def plus(a, b, sign=1):
    return [x+sign*y for x, y in zip(a, b, strict=True)]


def signed_digits(x, width):
    assert abs(x) < 1 << width
    sign = -1 if x < 0 else 1
    return [sign*((abs(x) >> j) & 1) for j in range(width)]


def decode(digits):
    # Each residue class within a sign uses disjoint digits.
    gap = max(1, max(map(abs, digits)).bit_length())
    result = 0
    for sign in (-1, 1):
        lanes = [0]*gap
        for bit, x in enumerate(digits):
            if x*sign > 0:
                chunk = abs(x) << bit
                assert not lanes[bit % gap] & chunk
                lanes[bit % gap] |= chunk
        result += sign*sum(lanes)
    return result


def pooled(matrix, vectors, split_inner, block):
    """Adjoin all digit columns. Partition only the indicated long side."""
    count = len(vectors)
    width = 1+max(abs(x).bit_length() for v in vectors for x in v)
    digits = [sum((signed_digits(x, width) for x in col), [])
              for col in zip(*vectors, strict=True)]
    assert len(digits) == len(matrix[0])
    if split_inner:
        out = [[0]*(width*count) for _ in matrix]
        for i in range(0, len(digits), block):
            part = matmul([row[i:i+block] for row in matrix],
                          digits[i:i+block])
            out = [plus(a, b) for a, b in zip(out, part, strict=True)]
            stats['inner blocks'] += 1
    else:
        out = []
        for i in range(0, len(matrix), block):
            out.extend(matmul(matrix[i:i+block], digits))
            stats['output blocks'] += 1
    by_slot = [[decode(row[j*width:(j+1)*width]) for row in out]
               for j in range(count)]
    for v, z in zip(vectors, by_slot, strict=True):
        assert z == matvec(matrix, v)
        stats['digit products'] += 1
    return by_slot


def triangular(n):
    # Independent chains with single and double edges.
    m = [[0]*n for _ in range(n)]
    inverse = [[0]*n for _ in range(n)]
    for i in range(n):
        m[i][i] = inverse[i][i] = 1
        if i and i % 9:
            m[i][i-1] = -rng.choice((1, 2))
            inverse[i] = plus(inverse[i], inverse[i-1], -m[i][i-1])
    assert matmul(m, inverse) == [[int(i == j) for j in range(n)]
                                  for i in range(n)]
    return m, inverse


def masks(a, n):
    """Ordinary forward circuit after cutting all answer wires."""
    all_masks = []
    prefix = 37
    for j, answer in enumerate(a):
        left = [int((prefix+5*i+j) % 7 < 3) for i in range(n)]
        right = [int((prefix*(i+1)+j) % 11 < 5) for i in range(n)]
        all_masks.append((left, right))
        prefix = (prefix*17+answer) % 193
    return all_masks


def adaptive_pool(n, d, count):
    m, r = triangular(n)
    mt, rt = transpose(m), transpose(r)
    # Small integer B and B' suffice to test the pooling identities.
    # V = R B and V' = R^T B' are materialized in this tiny test only.
    b, bt = [[[rng.randint(-5, 5) for _ in range(d)] for _ in range(n)]
             for _ in range(2)]
    v, vt = matmul(r, b), matmul(rt, bt)
    q = matmul(transpose(v), bt)
    a = [0]*count
    for j in range(count):
        left, right = masks(a, n)[j]
        arbitrary_tail = a[:j]+[rng.randrange(1 << n) for _ in a[j:]]
        assert masks(arbitrary_tail, n)[:j+1] == masks(a, n)[:j+1]
        a[j] = dot(matvec(r, left), right)
        stats['adaptive calls'] += 1
    x, y = map(list, zip(*masks(a, n), strict=True))

    def witnesses(mask_list, inverse, basis):
        coeff = [[rng.randint(-123, 123) for _ in range(d)]
                 for _ in mask_list]
        coeff[0][0] = -128
        short = [plus(matvec(inverse, mask), matvec(basis, c), -1)
                 for mask, c in zip(mask_list, coeff, strict=True)]
        return short, coeff

    w, c = witnesses(x, r, v)
    wt, ct = witnesses(y, rt, vt)
    block = 7
    bc = pooled(b, c, False, block)
    bct = pooled(bt, ct, False, block)
    btw = pooled(transpose(b), wt, True, block)

    def passing(j):
        return (plus(matvec(m, w[j]), bc[j]) == x[j] and
                plus(matvec(mt, wt[j]), bct[j]) == y[j])

    for j in range(count):
        assert passing(j)
        scalar = dot(w[j], y[j])+dot(c[j], btw[j])+dot(c[j], matvec(q, ct[j]))
        assert scalar == a[j] == dot(matvec(r, x[j]), y[j])
        stats['accepted scalars'] += 1
    # A wrong short witness is rejected precisely at its own slot.
    j = rng.randrange(count)
    w[j][rng.randrange(n)] += 1
    assert [i for i in range(count) if not passing(i)] == [j]
    stats['rejected slots'] += 1
    # A wrong proposed answer changes no earlier mask or its own mask.
    altered = a.copy()
    altered[j] += 1
    assert masks(altered, n)[:j+1] == masks(a, n)[:j+1]
    assert altered[j] != dot(matvec(r, x[j]), y[j])


def bands(g, cap, budget):
    """Pack adjacent length exponents greedily, then pack whole bands."""
    population = Counter(len(word).bit_length()-1 for word in g.word)
    data = []
    lo = total = 0
    end = max(population)+1
    for bit in range(end):
        if population[bit] > cap:
            if bit > lo:
                data.append((lo, bit, False))
            data.append((bit, bit+1, True))
            lo, total = bit+1, 0
            continue
        if bit-lo == cap or total+population[bit] > cap:
            data.append((lo, bit, False))
            lo, total = bit, 0
        total += population[bit]
    if end > lo:
        data.append((lo, end, False))
    assert data[0][0] == 0 and data[-1][1] == end
    assert all(x[1] == y[0] for x, y in zip(data, data[1:]))
    plan, low = [], 0
    for left, right, heavy in data:
        pop = sum(population[j] for j in range(left, right))
        assert 1 <= right-left <= cap
        assert (pop > cap) == heavy
        if heavy:
            assert right == left+1
            stats['heavy bands'] += 1
        elif right-left > 1:
            stats['wide light bands'] += 1
        if left-low >= budget:
            low = left
        assert right-low < budget+cap
        plan.append((left, right, heavy, low))
    for (a, b, x), (c, d, y) in zip(data, data[1:]):
        if not (x or y):
            assert d-a > cap or sum(population[j] for j in range(a, d)) > cap
    return plan[::-1]


def advice(g, roots, plan, groups):
    """External full-word oracle. Record only short descent decisions."""
    target = discrepancy(*(g.word[v] for v in roots))
    nodes, origin, instructions = list(roots), [0, 0], []
    for lo, hi, heavy, low in plan:
        scale = 1 << lo
        start = max(origin)
        remaining = target-start
        assert 0 <= remaining < 1 << hi
        digit = remaining >> lo
        event = None
        if digit and not heavy:
            side = int(origin[1] < origin[0])
            xx, xx_start = nodes[side], origin[side]
            yy = nodes[1-side]
            while True:
                assert scale <= len(g.word[xx]) < 1 << hi
                split = xx_start+g.left(xx)
                if start < split <= target:
                    break
                turn = int(split <= target)
                xx = g.children[xx][turn]
                if turn:
                    xx_start = split
            power = 1 << (remaining.bit_length()-1)
            key = xx, yy, power, 4*(split-start)//power
            groups[key].append(start-split)
            event = key, side, start-split
        moves = []
        for side, node in enumerate(nodes):
            if len(g.word[node]) < scale:
                moves.append(None)
                stats['skipped bands'] += 1
                continue
            while True:
                last, point = node, origin[side]
                if not g.children[node]:
                    turn = None
                    break
                split = point+g.left(node)
                turn = int(split <= target)
                if turn:
                    origin[side] = split
                node = g.children[node][turn]
                if len(g.word[node]) < scale:
                    break
            nodes[side] = node
            shift = next(k for k in range(-2, 7)
                         if 8*point+scale <= 8*(start+digit*scale)+2*k*scale
                         <= 8*(point+len(g.word[last]))-scale)
            moves.append((last, turn, shift))
        instructions.append((lo, low, digit, moves, event))
    assert origin == [target, target]
    return target, instructions


def descent(g, roots, instructions, stop, choices):
    """Use the paid digits, sampled correction and masked exact restarts."""
    p = (len(g.word)+1).bit_length()+7
    nodes = list(roots)
    masks_seen = [set(), set()]
    previous = None
    for lo, low, digit, moves, event in instructions:
        if low != previous:
            true = [g.position(mask) for mask in masks_seen]
            approx = [((pos-true[1]) << p) >> low for pos in true]
            stats['exact restarts'] += 1
            previous = low
        scale = 1 << (p+lo-low)
        selected = event is not None and event[0] in stop
        start = max(approx)
        for side, move in enumerate(moves):
            if selected:
                (xx, _, power, _), earlier, _ = event
                if side != earlier:
                    continue
                probe = approx[1-earlier]+((power << p) >> (low+1))
                last, turn = xx, 1
            elif move is not None:
                last, turn, shift = move
                probe = start+digit*scale+shift*scale//4
            else:
                continue
            while True:
                node = nodes[side]
                if node == last and turn is None:
                    assert not g.children[node]
                    break
                step = (g.left(node) << p) >> low
                stats['rounded lengths'] += step << low != g.left(node) << p
                if node == last:
                    right = turn
                else:
                    right = int(approx[side]+step <= probe)
                    assert abs(probe-approx[side]-step) >= scale//16
                if right:
                    approx[side] += step
                    masks_seen[side].add(node)
                nodes[side] = g.children[node][right]
                if node == last:
                    break
        if selected:
            key, earlier, offset = event
            split_base, correction = choices[key][offset]
            stats['sampled stops'] += 1
            use = earlier if split_base else 1-earlier
            return g.position(masks_seen[use])+correction
    assert g.position(masks_seen[0]) == g.position(masks_seen[1])
    stats['finished at leaves'] += 1
    return g.position(masks_seen[0])


def check_names(g, requests, cap, budget):
    groups = defaultdict(list)
    plan = bands(g, cap, budget)
    data = [advice(g, pair, plan, groups) for pair in requests]
    choices = {}
    for key, offsets in groups.items():
        x, y, _, _ = key
        choices[key] = formulas(g.word[x], g.left(x), g.word[y], offsets, stats)
    sample = {key for key in groups if rng.randrange(3) == 0}
    for roots, (want, instructions) in zip(requests, data, strict=True):
        # Check each possible stopping opportunity separately as well.
        stops = [set(), sample]+[{event[0]} for *_, event in instructions if event]
        for stop in stops:
            assert descent(g, roots, instructions, stop, choices) == want
            stats['name comparisons'] += 1


def test_names():
    for _ in range(10):
        g = Grammar()
        pairs = []
        for _ in range(20):
            size = rng.randint(2, 420)
            diff = rng.randrange(size)
            left = bytes(rng.choice(b"01") for _ in range(size))
            right = left[:diff]+bytes([left[diff] ^ 1])+left[diff+1:]
            pairs.append((g.parse(left, rng), g.parse(right, rng)))
        for cap in (2, 6, 23, 83):
            check_names(g, pairs, cap, 5)
    # Consecutive doublings with an odd short prefix force rounding.
    g = Grammar()
    a, b = 0, 1
    pairs = []
    for _ in range(19):
        a, b = g.join(a, b), g.join(b, a)
        left = g.join(1, a)
        right = g.join(1, b)
        pairs.append((g.join(left, a), g.join(left, b)))
        pairs.append((g.join(left, a), g.join(right, a)))
    pairs += [(0, 1)]
    for cap in (1, 3, 5, 11):
        for budget in (2, 4, 7):
            check_names(g, pairs, cap, budget)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    # Prices in the proof, as rational numbers.
    assert 1+Fraction(61, 100)*(Fraction(281, 100)-Fraction(3, 2)) < Fraction(9, 5)
    assert Fraction(138, 100)+Fraction(41, 100)*Fraction(201, 200) < Fraction(9, 5)
    assert Fraction(79, 100)+Fraction(201, 200) < Fraction(9, 5)
    for n in (9, 16, 27, 40):
        for slots in (1, 2, 5, 9):
            adaptive_pool(n, rng.randint(2, 9), slots)
    test_names()
    assert all(stats[k] > 0 for k in ('inner blocks', 'output blocks', 'rejected slots',
                                      'heavy bands', 'wide light bands', 'rounded lengths',
                                      'sampled stops', 'finished at leaves'))
    print(dict(stats))
