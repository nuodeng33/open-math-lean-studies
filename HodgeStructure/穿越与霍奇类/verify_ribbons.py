"""复核 第 81 份第 2 至 4 节的取等带状图，仅用 Python 标准库。

运行 py -3 -B verify_ribbons.py。默认检查 k=4..13、C=1..5、
0<=g<=floor((binom(k-1,2)C+1)/2) 的 2195 组。
可单独用 py -3 -B verify_ribbons.py k C g 查一张图。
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


def main():
    if not __debug__:
        raise RuntimeError("请在启用断言的解释器中运行，不要加 -O")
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


if __name__ == "__main__":
    main()
