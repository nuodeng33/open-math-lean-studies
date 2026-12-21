"""One frontier calculation in the MF-25 model. No external packages."""

from collections import Counter
from functools import lru_cache
from sys import argv

JUMP = __name__ == "__main__" and "--jump" in argv
targets = [1, 2, 4, 8, 12, 20, 32, 44, 56, 72, 88, 108]


def landing(D, e, m, L):
    # r + number of older pivots above r is nondecreasing in r
    upper = m * m + 1 - e
    R = min((x for x in D if x >= L), default=upper + 1)
    for i, a in enumerate(D):
        for j in range(i, len(D)):
            if upper - i - j < L:
                break
            t = a + D[j]
            r = L if t in D else t if t >= L else R
            if r <= upper - i - j and r + sum(x > r for x in D) <= upper - i - j:
                return True
    return False


def room(D, e, m, L):
    # Can the state be extended to any target >=L through exactly m gates?
    if e > m * m + 1 - L or D[0] << (m + 1 - len(D)) < L:
        return False
    if len(D) == m and not landing(D, e, m, L):
        return False
    if L <= m * (m - 1) - 1 - max(e, min(2, max(0, m - 2))):  # possible final a>r
        return True
    c = 2 * len(D) - e
    if not JUMP:
        if D[0] > L and L <= (m - 1) ** 2 + c - 3:
            return True
        r = max(D[0], L)
        if e > m * m + 1 - r:
            return False
        if len(D) <= 2:
            return True
        n = r - (m - 1) ** 2 - c
        return n <= 0 or (D[0] * D[0] << n) <= r * r
    # Optional stronger bound from BELLMAN-JUMP.md
    if D[0] > L:
        low = min(u + 3 * sum(x > u for x in D) for u in (L, *D) if L <= u < D[0])
        if low <= (m - 1) ** 2 + c:
            return True
    r = max(D[0], L)
    if e > m * m + 1 - r:
        return False
    d = r - (m - 1) ** 2 - c + 2
    return d <= 0 or ((D[0] << (d // 2)) * (3 if d % 2 else 2) <= 2 * r)


def budget(D, e, goals):
    return max(
        (m * m + 1 - r for m, r in goals if m >= len(D) and room(D, e, m, r)),
        default=-1,
    )


def support(D):
    # old products use only pairs dominated by at least one pair summing into D
    pairs = [(a, b) for i, a in enumerate(D) for b in D[i:]]
    oldheads = [(a, b) for a, b in pairs if a + b in D]
    old = [(x, y) for x, y in pairs if any(x <= a and y <= b for a, b in oldheads)]
    return pairs, old


def core(D, a, b, z):
    k = len(D) - 1
    L = {a + x for x in D if 0 < x < b and z < a + x and a + x not in D}
    R = {b + x for x in D if 0 < x < a and z < b + x and b + x not in D}
    c = D.index(a) + D.index(b)
    base = max(c + len(L | R), 2 * k - z + 1 + sum(x < z for x in D))
    if len(D) >= 4 and D[:2] == (2 * a, a) and a == b and 2 * D[2] > max(z, a + D[3]):
        base = max(base, c + 2)
    # low-column elimination in the two moving inputs
    y = sorted(
        [a + x for x in D if x < b and a + x < z]
        + [b + x for x in D if x < a and b + x < z]
    )
    for n, u in enumerate(y, 1):
        base = max(base, c + len(L | R) + n - u + sum(x <= u for x in D))
    return base


def packed(D, a, b, data):
    pairs, old = data
    E = [x + y for x, y in pairs if x <= a and y <= b]
    Eset = set(E)
    U = E + [x + y for x, y in old if x > a or y > b]
    Uset = set(U)

    # Ranks of V+T(E) from two complementary bounds.
    def defect(rows):
        return max(i - d for i, d in enumerate(sorted(rows), 1))

    rank = min(len(U) - defect(U) - len(D), len(E) - defect(E + list(D)))
    # If the new pivot is not a sum, it requires at least one collision above.
    vmax = max((y for y, n in Counter(U).items() if n >= 2), default=0)
    return Eset, rank, vmax, Uset


def children(D, e, limit, stop=None, need=None):
    k = len(D) - 1
    data = None
    if limit < e:
        return
    for i, a in enumerate(D):
        for j in range(i, len(D)):
            if e + i + j > limit:
                break
            b = D[j]
            t = a + b
            if t not in D:
                zs = (t,)
            else:
                hi = t - 1
                if t == D[0] and sum((t - x in D and x * 2 >= t) for x in D) == 1:
                    hi = min(
                        hi,
                        max(
                            a + (D[j + 1] if j < k else 0),
                            b + (D[i + 1] if i < k else 0),
                        ),
                    )
                zs = (
                    range(hi, 2, -1)
                    if need is None
                    else ((need,) if need <= hi else ())
                )
            if stop:
                top = k * (k + 2) + 2 - e - i - j
                if D[0] < stop and t < stop:
                    continue
                if not any(stop <= v <= top for v in D):
                    if t < stop:
                        continue
                    if t in D:
                        zs = range(min(hi, top), stop - 1, -1)
            if t in D:
                forced = sorted(
                    {a + x for x in D if x < b and a + x not in D}
                    | {b + x for x in D if x < a and b + x not in D},
                    reverse=True,
                )
                fee = limit - e - i - j
                floor = forced[fee] if fee < len(forced) else 0
            else:
                floor = 0
            info = None
            for z in zs:
                if z < floor:
                    break
                if z in D or (need is not None and z != need):
                    continue
                if stop and z > k * (k + 2) + 2 - e - i - j:
                    continue
                ll = core(D, a, b, z)
                if e + ll > limit:
                    continue
                if data is None:
                    data = support(D)
                if info is None:
                    info = packed(D, a, b, data)
                E, rank, vmax, U = info
                if z not in U and z > vmax:
                    continue
                d = rank - sum(x > z and x not in D for x in E) - 1
                ll = max(ll, 2 * k - d)
                if e + ll > limit:
                    continue
                yield a, b, z, e + ll


def reverse(D, a, b, z, r, stack, bound, front):
    # carry only scalar rank bounds for possible cuts at the end
    @lru_cache(None)
    def peel(Q, A, Z, K, j):
        k = len(Q) - 1
        if Q not in stack[k]:
            return False
        loss = stack[k][Q][0]
        if loss > K:
            return False
        if A >= Z:
            return True
        n = len(Q)
        if j >= 2:
            q = min(2 * j, n)
            f = q * n - q * (q - 1) // 2
            if Q[0] <= r < 2 * Q[0] and n >= 2:
                u = 1 + sum(Q[0] + v > max(2 * Q[1], r) for v in Q[1:])
                f -= min(u, q)
            if k * (k - 1) - loss + n + 1 + f < r + 1:
                return False
        if not k or j >= front:
            return True
        for w in Q[:-1]:
            C = tuple(d for d in Q if d != w)
            if C not in stack[k - 1]:
                continue
            e = stack[k - 1][C][0]
            if w > r and j == 1 and a + b < w:
                continue
            for i, h, y, e1 in children(C, e, K, need=w):
                if y != w:
                    continue
                if peel(C, max(A, i), min(Z, w), K - (e1 - e), j + 1):
                    return True
        return False

    return peel(D, a, z, bound, 1)


def witness_table():
    # Ordinary edges, or repeated pairs with the largest possible new pivot
    A = ((1, 1), (2, 2), (4, 4))
    B = A + ((8, 4),)
    C = B + ((12, 8),)
    return [
        A[:1],
        A[:2],
        A,
        B,
        C,
        C + ((20, 12),),
        B + ((12, 12),) * 2 + ((24, 20),),
        B + ((12, 2), (14, 14), (14, 14), (28, 28)),
        A + ((8, 1), (9, 9), (9, 9), (18, 18), (18, 18), (36, 36)),
        A[:2]
        + ((4, 2), (6, 2), (8, 6), (14, 8), (14, 8), (22, 22), (22, 22), (44, 44)),
        A + ((8, 1), (9, 9), (9, 9), (18, 18), (18, 18), (36, 36), (36, 36), (72, 36)),
    ]


def rank(rows, p=101):
    basis = {}
    for x in rows:
        for i, u in enumerate(x):
            if u % p:
                if i in basis:
                    x[:] = [(v - u * w) % p for v, w in zip(x, basis[i])]
                else:
                    inv = pow(u, -1, p)
                    basis[i] = [v * inv % p for v in x]
                    break
    return len(basis)


def chart(word, seed=1, p=101):
    if p not in (101, 127, 131, 257, 65537):
        raise ValueError("unsupported modulus")

    def draw():
        nonlocal seed
        seed = seed * 48271 % 2147483647
        return seed % p

    W = {1: None}

    def line(a):
        return [(a, 1)] + [(v, draw()) for v in sorted(W) if v < a]

    ops = []
    for a, b in word:
        if a not in W or b not in W:
            raise ValueError("missing factor label")
        y = a + b
        if y in W:
            if W[y] != (a, b):
                raise ValueError("required first copy missing")
            z = max(
                a + max([0] + [v for v in W if v < b]),
                b + max([0] + [v for v in W if v < a]),
            )
            if z in W:
                raise ValueError("repeated edge has no fresh head")
            minus = y
        else:
            z, minus = y, 0
        ops.append((line(a), line(b), minus, z))
        W[z] = (a, b) if minus == 0 else None
    out = {v: draw() for v in W}

    def row(x):
        R = out.copy()
        V = {1: x}
        trail = []
        for A, B, minus, z in ops:
            a, b = (sum(V[i] * u for i, u in H) % p for H in (A, B))
            V[z] = (a * b - V.get(minus, 0)) % p
            trail.append((a, b, A, B, minus, z))
        result = [1, *V.values()]
        for a, b, A, B, minus, z in reversed(trail):
            if minus:
                R[minus] = (R[minus] - R[z]) % p
            for d, I in ((a, B), (b, A)):
                for j, (i, u) in enumerate(I):
                    R[i] = (R[i] + R[z] * d * u) % p
                    if j:
                        result.append(R[z] * d * V[i] % p)
        return result

    r = max(W)
    if p <= r:
        raise ValueError("use a prime > degree")
    mat = [row(x) for x in range(r + 1)]
    return r, rank(mat, p), len(mat[0])


def scan(goals, cutoff=45000, verbose=True):
    # map budgets to the first degree to test at that budget
    maxm = max(goals)
    future = tuple(goals.items())
    L = {(1,): (0, ())}
    stack = []
    survivors = []
    for k in range(maxm):
        stack.append(L)
        N = {}
        counts = Counter()
        goal = goals.get(k + 1)
        for D, (e, word) in L.items():
            lim = budget(D, e, future)
            for a, b, z, g in children(D, e, lim, goal if k == maxm - 1 else None):
                Dp = tuple(sorted((*D, z), reverse=True))
                if goal:
                    for h, r in enumerate(Dp):
                        if r < goal or r < z:
                            break
                        if g + h + r > (k + 1) ** 2 + 1:
                            continue
                        bd = (k + 1) ** 2 + 1 - r - h - (g - e)
                        for depth in sorted({1, 2, 3, k + 1}):
                            if depth > 1 and not reverse(
                                D, a, b, z, r, stack, bd, depth
                            ):
                                break
                            counts[r, depth] += 1
                        else:
                            survivors.append((k + 1, r, g, word + ((a, b, z),)))
                if k == maxm - 1 or budget(Dp, g, future) < 0:
                    continue
                if Dp not in N or N[Dp][0] > g:
                    N[Dp] = g, word + ((a, b, z),)
                    if len(N) > cutoff:
                        raise RuntimeError(
                            ("state cap, no conclusion at this depth", k + 1, cutoff)
                        )
        if verbose:
            print(k + 1, len(L), "states", sorted(counts.items()), flush=True)
        L = N
    return survivors


if __name__ == "__main__":
    if JUMP:
        argv.remove("--jump")
    if len(argv) == 1:
        for m, word in enumerate(witness_table(), 1):
            r, d, cols = chart(word, p=101 if m <= 10 else 127)
            print(m, "products", r, "degree", d, "rank", cols, "parameters")
            if len(word) != m or r != targets[m] or d != r + 1:
                raise ValueError((m, r, d, cols))
        if scan({m: r + 1 for m, r in enumerate(targets) if m}):
            raise ValueError("surviving transition")
        print("PASS: algebraic maxima", targets[1:])
    elif len(argv) in (3, 4):
        # probe exact m-gate irredundant histories with final added pivot <=r
        m, r = map(int, argv[1:3])
        if m < 3 or r < 3:
            raise ValueError("use m >= 3 and r >= 3")
        if m == 12:
            w = (
                (1, 1),
                (2, 2),
                (4, 2),
                (6, 1),
                (7, 7),
                (14, 7),
                (14, 7),
                (21, 21),
                (21, 21),
                (42, 42),
                (42, 42),
                (84, 42),
            )
            check = chart(w, p=257)
            if check != (126, 127, 132):
                raise ValueError(check)
            print("12 products, lower witness (degree, rank, columns)", check)
        left = scan({m: r}, *(map(int, argv[3:])))
        print("unresolved", Counter(row[1] for row in left))
        for row in sorted(left, reverse=True)[:3]:
            print("illustrative cheapest prefix, terminal transition", row)
    else:
        raise ValueError("pass M MIN_DEGREE [STATE_CAP] or no arguments")
