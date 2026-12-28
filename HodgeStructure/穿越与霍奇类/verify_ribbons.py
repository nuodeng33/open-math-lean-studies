"""复核 第 81 份第 2 至 4 节的取等带状图，仅用 Python 标准库。

用可用的 Python 3 解释器执行 -B verify_ribbons.py。默认检查 k=4..13、C=1..5、
0<=g<=floor((binom(k-1,2)C+1)/2) 的 2195 组及第 94 份的 879 组。
在脚本文件名后追加 k C g 三个整数可单独查一张图。
追加 --mixed 检查混合范围的 879 组，--mixed k m C g 单独查一张。
"""

from sys import argv


def check(k, C, g):
    h, p = k - 2, k - 1
    M = h * p * C // 2
    if not (k >= 4 and C >= 1 and 0 <= g <= (M + 1) // 2):
        raise ValueError((k, C, g))

    # 用每个顶点的入半边编号。角标属于从 e 转向 rotation[e] 所经过的角。
    mate, rotation, weight, mark = [], [], [], []
    vertices = 0

    def vertex(corners):
        nonlocal vertices
        vertices += 1
        n = len(corners)
        assert sum(corners) + n == k
        assert all(0 <= a < h for a in corners)
        ports = list(range(len(mate), len(mate) + n))
        for i, a in enumerate(corners):
            mate.append(-1)
            rotation.append(ports[(i + 1) % n])
            weight.append(1 + corners[i - 1] + a)
            mark.append(a)
        return ports

    def join(i, j):
        assert i != j and mate[i] == mate[j] == -1
        assert weight[i] + weight[j] == p
        mate[i], mate[j] = j, i

    def ordinary():
        return vertex([0] * k)

    def triple():
        return vertex([0, 0, h - 1])

    outer, inner = [], []
    odd_case = h * C % 2
    if not odd_case:
        outer = ordinary()
        extra_ordinary = h * C // 2 - 1
    else:
        b = (h - 1) // 2
        cycle = []
        for j in range(h):
            ports = vertex([b] + [0] * (b + 2))
            cycle.append(ports[:2])
            if j == 0:
                inner = ports[2:]
                cycle[j].reverse()
            else:
                outer.extend(ports[2:])
        for j in range(h):
            join(cycle[j][1], cycle[(j + 1) % h][0])
        extra_ordinary = h * (C - 1) // 2

    for _ in range(extra_ordinary):
        new = ordinary()
        r, u, w = triple()
        join(outer.pop(), r)
        join(new.pop(), w)
        outer.extend([u] + new)

    assert len(outer) + len(inner) == M + 1 - odd_case

    def attach(roots, orientations):
        ends = []
        assert len(roots) == len(orientations)
        for root, sign in zip(roots, orientations):
            r, u, w = triple()
            if sign < 0:
                r, w = w, r
            join(root, r)
            ends.append((u, w))
        for i, (u, _) in enumerate(ends):
            join(u, ends[(i + 1) % len(ends)][1])

    handles = g
    if odd_case and M % 2 and 2 * g == M + 1:
        attach([inner.pop(), outer.pop(), outer.pop()], [1, 1, -1])
        handles -= 2

    outer.extend(inner)
    for _ in range(handles):
        attach([outer.pop(), outer.pop()], [1, -1])
    while outer:
        attach([outer.pop()], [1])

    assert -1 not in mate
    edges = len(mate) // 2
    assert edges - vertices == M

    # 旋转和边配对生成的轨道须只有一个。
    component, todo = set(), [0]
    while todo:
        i = todo.pop()
        if i not in component:
            component.add(i)
            todo.extend([rotation[i], mate[i]])
    assert len(component) == len(mate)

    # 沿面追踪链环状态，并独立按第 80 份第 4 节的分裂标号复查。
    incoming, outgoing = [-1] * len(mate), [-1] * len(mate)
    seen, faces, exponent_a = set(), 0, 0
    for start in range(len(mate)):
        if start in seen:
            continue
        e = start
        i = 0
        faces += 1
        total = 0
        while e not in seen:
            seen.add(e)
            a = mark[e]
            total += a
            j = (i - a) % h
            carry = int(i < a)
            s, t = j + carry, i + 1 - carry
            assert (s, t) == ((j + 1, i) if i < j else (j, i + 1))
            assert 0 <= s < p and 0 <= t < p and s != t
            incoming[e], outgoing[rotation[e]] = s, t
            exponent_a += s - t
            e, i = mate[rotation[e]], j
        assert e == start and i == 0 and total % h == 0

    # 各顶点盘的字必须在 C_k * C_p 中闭合。
    seen.clear()
    for start in range(len(mate)):
        if start in seen:
            continue
        e = start
        local = 0
        while e not in seen:
            seen.add(e)
            local += incoming[e] - outgoing[rotation[e]]
            e = rotation[e]
        assert local % k == 0
    exponent_b = 0
    for e, f in enumerate(mate):
        assert (outgoing[e] + outgoing[f] - incoming[e] - incoming[f]) % p == 0
        exponent_b += outgoing[e] - incoming[f]
    assert exponent_a == -k * p * C
    assert exponent_b == -exponent_a
    assert p * exponent_a + k * exponent_b == k * p * C
    assert faces == M + 2 - 2 * g
    return dict(k=k, C=C, g=g, vertices=vertices, edges=edges, faces=faces,
                exponent_a=exponent_a, exponent_b=exponent_b)


def check_mixed(k, m, C, g):
    """复核 第 94 份 第 5.3 节。角按正序编号 j，端口 j 在角 j 和 j+1 之间。"""
    if not 2 * m < k < 3 * m or C < 1:
        raise ValueError((k, m, C, g))
    d = 3 * m - k
    M = (m * C + m - d - 1) // (m - d)
    if not 0 <= g <= (M + 1) // 2:
        raise ValueError((k, m, C, g))
    remainder = m * (M - C) - M * d
    overlap = []
    for _ in range(M):
        extra = min(m - 1 - d, remainder)
        overlap.append(d + extra)
        remainder -= extra
    assert remainder == 0
    assert sum(overlap) == m * (M - C)
    assert all(d <= t <= m - 1 for t in overlap)

    corners, mate, transport = [], {}, {}
    twice_total = 0

    def vertex(triple):
        nonlocal twice_total
        v = len(corners)
        assert all(len(block) == m and min(block) >= 0 and max(block) < k
                   for block in triple)
        corners.append(triple)
        for j, first in enumerate(triple):
            second = triple[(j + 1) % 3]
            u = hi = lo = 0
            for x in range(k):
                u += int(x in first) - int(x in second)
                hi = max(hi, u)
                lo = min(lo, u)
            assert u == 0
            twice_total += hi + lo
        return [3 * v + j for j in range(3)]

    def profile(e):
        v, j = divmod(e, 3)
        first, second = corners[v][j], corners[v][(j + 1) % 3]
        return [(x, int(x in first) + 2 * int(x in second))
                for x in sorted(first | second)]

    def join(e, f):
        assert e not in mate and f not in mate and e != f
        left, right = profile(e), profile(f)
        n = len(left)
        assert n == len(right) and n < k
        shifts = []
        for shift in range(n):
            if all(right[(i + shift) % n][1] == (3 if mask == 3 else 3 - mask)
                   for i, (_, mask) in enumerate(left)):
                shifts.append(shift)
        assert shifts
        shift = shifts[0]
        mate[e], mate[f] = f, e
        transport[e] = {x: right[(i + shift) % n][0]
                        for i, (x, _) in enumerate(left)}
        transport[f] = {y: x for x, y in transport[e].items()}

    final_handle = (2 * g == M + 1)
    groups = [[0, 1, 2]] if final_handle else []
    reflected = {2} if final_handle else set()
    i = 3 if final_handle else 0
    handles = g - 2 if final_handle else g
    while i < M:
        if handles:
            groups.append([i, i + 1])
            reflected.add(i + 1)
            i += 2
            handles -= 1
        else:
            groups.append([i])
            i += 1
    assert handles == 0

    xs, ys = [], []
    for i, t in enumerate(overlap):
        x = vertex([set(range(m)), set(range(m - t, 2 * m - t)),
                    set(range(2 * m - t, 3 * m - t))])
        if i == 0 and final_handle:
            x[1], x[2] = x[2], x[1]
        P = set(range(m))
        Q = set(range(t)) | set(range(m, 2 * m - t))
        R = {0} | set(range(2 * m - t, 3 * m - t - 1))
        if i in reflected:
            y = vertex([{k - 1 - a for a in block} for block in (Q, P, R)])
            y[1], y[2] = y[2], y[1]
        else:
            y = vertex([P, Q, R])
        xs.append(x)
        ys.append(y)
        join(x[0], y[0])

    for i, x in enumerate(xs):
        join(x[1], xs[(i + 1) % M][2])
    for group in groups:
        for j, i in enumerate(group):
            join(ys[i][1], ys[group[(j + 1) % len(group)]][2])
    assert len(mate) == 6 * M

    seen, faces = set(), 0
    for start in range(6 * M):
        if start in seen:
            continue
        e = start
        initial = sorted(corners[e // 3][e % 3])
        ordered = initial[:]
        while e not in seen:
            seen.add(e)
            ordered = [transport[e][x] for x in ordered]
            v, j = divmod(mate[e], 3)
            e = 3 * v + (j + 1) % 3
            assert set(ordered) == corners[v][(j + 1) % 3]
        assert e == start and ordered == initial
        faces += 1
    assert twice_total == 2 * m * C
    assert faces == M + 2 - 2 * g
    return dict(k=k, m=m, C=C, g=g, M=M, faces=faces,
                contribution=twice_total // 2)


def mixed_suite():
    count = 0
    for m in range(2, 11):
        for k in range(2 * m + 1, 3 * m):
            for C in range(1, 5):
                M = (m * C + k - 2 * m - 1) // (k - 2 * m)
                for g in range((M + 1) // 2 + 1):
                    check_mixed(k, m, C, g)
                    count += 1
    assert count == 879
    print(f"PASS {count} mixed profiles")


def main():
    if not __debug__:
        raise RuntimeError("请在启用断言的解释器中运行，不要加 -O")
    if argv[1:] == ["--mixed"]:
        mixed_suite()
        return
    if len(argv) == 6 and argv[1] == "--mixed":
        print(check_mixed(*map(int, argv[2:])))
        return
    if len(argv) == 4:
        print(check(*map(int, argv[1:])))
        return
    if len(argv) != 1:
        raise SystemExit("usage: verify_ribbons.py [k C g]")
    count = 0
    for k in range(4, 14):
        for C in range(1, 6):
            M = (k - 2) * (k - 1) * C // 2
            for g in range((M + 1) // 2 + 1):
                check(k, C, g)
                count += 1
    assert count == 2195
    print(f"PASS {count} profiles")
    mixed_suite()


if __name__ == "__main__":
    main()
