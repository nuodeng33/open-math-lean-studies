"""Exact finite-field check for the two marked points of Zywina's curve."""
from itertools import product


def F(x, y, z):
    return x ** 3 * y - x ** 2 * y ** 2 + x ** 2 * z ** 2 + x * y ** 3 - x * y * z ** 2 - x * z ** 3 - y ** 4 + y ** 3 * z - y ** 2 * z ** 2 - y * z ** 3


def grad(x, y, z):
    return (3 * x ** 2 * y - 2 * x * y ** 2 + 2 * x * z ** 2 + y ** 3 - y * z ** 2 - z ** 3, x ** 3 - 2 * x ** 2 * y + 3 * x * y ** 2 - x * z ** 2 - 4 * y ** 3 + 3 * y ** 2 * z - 2 * y * z ** 2 - z ** 3, 2 * x ** 2 * z - 2 * x * y * z - 3 * x * z ** 2 + y ** 3 - 2 * y ** 2 * z - 3 * y * z ** 2)


def pts(q):
    return [(1, y, z) for y in range(q) for z in range(q) if F(1, y, z) % q == 0] + [(0, 1, z) for z in range(q) if F(0, 1, z) % q == 0] + [(0, 0, 1)]


def norm(A, q):
    d = pow(next((t for t in A if t % q)), -1, q)
    return tuple((t * d % q for t in A))


def cross(A, B, q):
    x, y, z = A
    a, b, c = B
    return norm((y * c - z * b, z * a - x * c, x * b - y * a), q)


def mult(R, L, q):
    if norm(grad(*R), q) != L:
        return 1
    h = next((i for i, x in enumerate(R) if x != 0))
    v = [0, 0, 0]
    v[(h + 1) % 3] = L[(h + 2) % 3]
    v[(h + 2) % 3] = -L[(h + 1) % 3]
    f1 = F(*(a + b for a, b in zip(R, v)))
    fm = F(*(a - b for a, b in zip(R, v)))
    if (f1 + fm - 2 * F(*v)) % q:
        return 2
    return 3 if f1 % q else 4


def lines(pt, q):
    d = {}
    for i, A in enumerate(pt):
        for B in pt[:i]:
            L = cross(A, B, q)
            d.setdefault(L, set()).update((A, B))
        T = norm(grad(*A), q)
        d.setdefault(T, set()).add(A)
    return {L: b for L, pp in d.items() if len((b := [A for A in sorted(pp) for _ in range(mult(A, L, q))])) == 4}


def solve(q, p, P, Q):
    pt = pts(q)
    ll = lines(pt, q)
    M = ll.get(cross(P, Q, q), [])[:]

    def residual(R):
        for b in ll.values():
            if R not in b:
                continue
            g = b[:]
            g.remove(R)
            if P not in g and Q not in g:
                return g
    if M:
        M.remove(P)
        M.remove(Q)
        R1 = residual(M[0])
        R2 = residual(M[1])
        D = R1 + R2 if R1 and R2 else None
    else:
        D = None
    J = [R for R in pt if R not in [P, Q]]
    z = next((pow(i, (q - 1) // p, q) for i in range(2, q) if pow(i, (q - 1) // p, q) != 1))
    lg = {pow(z, i, q): i for i in range(p)}
    A = []
    for (a, b, c), g in ll.items():
        x = (a * P[0] + b * P[1] + c * P[2]) % q
        y = (a * Q[0] + b * Q[1] + c * Q[2]) % q
        if not (x and y):
            continue
        rhs = lg[pow(x * pow(y, -1, q) % q, (q - 1) // p, q)]
        A.append([g.count(R) for R in J] + [-1, rhs])
    n = len(J) + 1
    k = 0
    for i in range(n):
        j = next((j for j in range(k, len(A)) if A[j][i] % p), None)
        if j is None:
            continue
        A[k], A[j] = (A[j], A[k])
        A[k] = [x * pow(A[k][i], -1, p) % p for x in A[k]]
        for j in range(len(A)):
            if j != k and A[j][i]:
                A[j] = [(b - A[j][i] * a) % p for a, b in zip(A[k], A[j])]
        k += 1
    if (len(pt), len(A), n, k, z) != {19:(24,27,23,22,7), 31:(28,26,27,26,2),
                                     61:(64,172,63,61,47), 71:(79,272,78,76,54)}[q]:
        raise ArithmeticError('incidence matrix')
    print(q, p, 'points', len(pt), 'rows', len(A), 'unknowns', n, 'rank', k, 'root', z)
    if any((row[-1] % p for row in A[k:])):
        return (q, p, len(pt), len(ll), n - k, 'Obstruct')
    if k == n - 1 and D is not None:
        h = {R: 0 for R in J + [None]}
        for r in A[:k]:
            h[(J + [None])[next((i for i, x in enumerate(r[:-1]) if x))]] = r[-1]
        s = -len(J) % p
        t = -sum((h[R] for R in J)) % p
        u = sum((h[R] for R in D)) % p
        return (q, p, len(pt), len(ll), n - k, 'ok', D, (s, t, u, s ** 5 * (6 * t - s * u) % p))
    return (q, p, len(pt), len(ll), n - k, '?')


def count(q, r):
    n = next((i for i in range(2, q) if pow(i, (q - 1) // r, q) != 1)) if r > 1 else 1
    R = list(product(range(q), repeat=r))
    z = (0,) * r
    e = (1,) + (0,) * (r - 1)

    def add(*vs):
        return tuple((sum(c) % q for c in zip(*vs)))

    def sc(k, x):
        return tuple((k * c % q for c in x))
    if r == 3:

        def mul(x, y):
            a, b, c = x
            d, e, f = y
            return ((a * d + n * (b * f + c * e)) % q, (a * e + b * d + n * c * f) % q, (a * f + b * e + c * d) % q)
    elif r == 2:

        def mul(x, y):
            return ((x[0] * y[0] + n * x[1] * y[1]) % q, (x[1] * y[0] + x[0] * y[1]) % q)
    else:

        def mul(x, y):
            return (x[0] * y[0] % q,)
    sq = {mul(x, x): x for x in R}
    cu = {mul(x, mul(x, x)) for x in R}
    # Solve a*z^3 + b*z^2 + z + d after the substitution 3*a*z+b.
    # Three projective points lie on the excluded line y=0.
    result = 3
    for x in R:
        x2 = mul(x, x)
        a = sc(-1, add(x, e))
        b = add(x2, a)
        d = mul(add(x, sc(-1, e)), add(x2, e))
        if a == z:
            disc = add(e, sc(-4, mul(b, d)))
            result += 1 if disc == z or b == z else 2 * int(disc in sq)
            continue
        b2 = mul(b, b)
        c = add(sc(3, a), sc(-1, b2))
        u = add(sc(2, mul(b, b2)), sc(-9, mul(a, b)), sc(27, mul(mul(a, a), d)))
        v = sc(-pow(2, -1, q), u)
        dis = add(mul(v, v), mul(c, mul(c, c)))
        if dis == z:
            result += 1 if c == z else 2
        elif dis not in sq:
            result += 1
        else:
            s = add(v, sq[dis])
            if s == z:
                s = add(v, sc(-1, sq[dis]))
            result += 3 * int(s in cu)
    return result
expected = {19: (24, 382, 6981, 8759), 31: (28, 942, 29485, 25807)}
for q in [19, 31]:
    a, b, c = [count(q, r) for r in range(1, 4)]
    order = (a ** 3 + 3 * a * b + 2 * c) // 6 - q * a
    if (a, b, c, order) != expected[q] or a != len(pts(q)):
        raise ArithmeticError('point count')
    print(q, a, b, c, order)
for q, p in [(19, 3), (31, 5), (61, 3), (71, 5)]:
    result = solve(q, p, (0, 0, 1), (1, 1, 0))
    if q < 50:
        if result[5] != 'ok' or result[-1] != {19:(2,0,2,1), 31:(4,2,1,2)}[q]:
            raise ArithmeticError('nonvanishing')
        print('canonical divisor', result[-2], 'readings', result[-1])
    elif result[5] != 'Obstruct':
        raise ArithmeticError('consistency')
    else:
        print('inconsistent')
print('OK')
