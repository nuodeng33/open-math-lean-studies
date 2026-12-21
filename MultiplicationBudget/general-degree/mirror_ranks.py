"""Exact finite-field maximal differential ranks at mirror-fixed controls."""

P = 1009
assert all(P % j for j in range(2, 32))


def vector(degree, value=1):
    return ([0] * degree + [value % P], [0] * (degree + 1))


def shifted(f, a, g):
    m = max(len(f[0]), len(g[0]))
    x, y = (row + [0] * (m - len(row)) for row in f)
    for i, (v, w) in enumerate(zip(*g)):
        x[i] = (x[i] + a[0] * v) % P
        y[i] = (y[i] + a[0] * w + a[1] * v) % P
    return x, y


def multiply(f, g):
    n = len(f[0]) + len(g[0]) - 1
    x, y = [0] * n, [0] * n
    for i, (u, v) in enumerate(zip(*f)):
        for j, (a, b) in enumerate(zip(*g)):
            x[i + j] = (x[i + j] + u * a) % P
            y[i + j] = (y[i + j] + u * b + v * a) % P
    return x, y


def linear(f, weights, basis):
    assert len(weights) == len(basis)
    for a, b in zip(weights, basis):
        f = shifted(f, a, b)
    return f


def pair(f, weights, basis):
    n = len(basis)
    return multiply(
        linear(f, weights[:n], basis),
        linear(f, weights[n:], basis),
    )


def evaluate(r, point, index):
    xs = iter((v, int(i == index)) for i, v in enumerate(point))

    def take(n):
        return [next(xs) for _ in range(n)]

    def mixed(a, b, basis):
        t = next(xs)
        z = shifted(a, t, shifted(b, (-1, 0), a))
        return linear(z, take(len(basis)), basis)

    def next_two(a, b, basis):
        return [multiply(mixed(a, b, basis), mixed(a, b, basis)) for _ in range(2)]

    t = next(xs)
    c = shifted(vector(4), t, vector(3))
    if r == 56:
        q = linear(vector(6), take(2), [vector(5), vector(3)])
    else:
        t2 = 2 * t[0], 2 * t[1]
        q = shifted(vector(8), t2, vector(7))
        q = linear(q, take(3), [vector(j) for j in (6, 5, 3)])
    basis = [vector(1), vector(2), c, q]
    h = multiply(vector(1), linear(q, take(3), basis[:3]))
    if r == 56:
        d = pair(h, take(8), basis)
        basis.append(h)
        a, b = [pair(d, take(10), basis) for _ in range(2)]
        basis.append(d)
    else:
        p1, p2 = [pair(h, take(8), basis) for _ in range(2)]
        basis.append(h)
        a, b = next_two(p1, p2, basis)
        basis.extend((p1, p2))
    top = multiply(mixed(a, b, basis), mixed(a, b, basis))
    regs = [vector(0), *basis, a, b]
    z = linear(top, take(len(regs)), regs)
    assert next(xs, None) is None
    assert len(z[0]) == r + 1 and z[0][-1] == 1 and z[1][-1] == 0
    assert not any(z[0][1::2])
    return z[1][:-1]


def controls(r):
    seed = 17

    def get():
        nonlocal seed
        seed = (seed * 73 + 37) % P
        return seed

    def draw(n):
        return [get() for _ in range(n)]

    def reflect(v, signs):
        # The fixed controls are actual integers before reduction.
        return [x * a for x, a in zip(v, signs)]

    even = [0, 0, 0] if r == 56 else [0, get(), 0, 0]
    even.extend([0, get(), get()])
    if r == 56:
        v = draw(4)
        even += v + reflect(v, [1, -1, -1, -1])
        v = draw(10)
        even += v + reflect(v, [-1, 1, 1, 1, -1] * 2)
        u = get()
        v = draw(6)
        even += [u] + v + [1 - u] + reflect(v, [-1, 1, 1, 1, -1, 1])
        h = get()
        even += [get(), 0, get(), get(), get(), 0, get(), h, h]
    else:
        v = draw(8)
        even += v + reflect(v, [1, -1, -1, -1] * 2)
        v = draw(12)
        z = []
        for i in (0, 6):
            z += [1 - v[i]] + reflect(v[i + 1 : i + 6], [-1, 1, 1, 1, -1])
        even += v + z
        u = get()
        v = draw(7)
        even += [u] + v + [1 - u] + reflect(v[:5], [-1, 1, 1, 1, -1]) + [v[6], v[5]]
        h, j = get(), get()
        even += [get(), 0, get(), get(), get(), 0, h, h, j, j]
    assert len(even) == r + 1
    return even


def rank(rows):
    pivots = {}
    for row in rows:
        for j, a in enumerate(row):
            if not a:
                continue
            if j not in pivots:
                pivots[j] = [(x * pow(a, -1, P)) % P for x in row]
                break
            for k in range(j, len(row)):
                row[k] = (row[k] - a * pivots[j][k]) % P
    return len(pivots)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please enable assertions")
    for r in (56, 72):
        point = controls(r)
        jac = [evaluate(r, point, i) for i in range(len(point))]
        a, b = (rank([col[h::2] for col in jac]) for h in (0, 1))
        print("degree", r, "fixed parameter, even and odd ranks", a, b)
        assert (a, b) == (r // 2, r // 2 - 1)
