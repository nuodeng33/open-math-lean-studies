"""Propose and certify a real open image using frozen product blocks.

Python 3.9+, standard library. All filters are for proposal selection.
A missed witness or rank deficiency has no upper-bound interpretation.
"""

from itertools import product
from sys import argv


def prefixes(m):
    # Powers of two followed by at most two smaller-power increments.
    for k in range(1, m - 1):
        power = 1 << k
        if power > m * m + 1:
            break
        chain = tuple((1 << j, 1 << j) for j in range(k))
        for n in range(3):
            for increments in product(range(k), repeat=n):
                p = power
                w = list(chain)
                for j in increments:
                    w.append((p, 1 << j))
                    p += 1 << j
                yield tuple(w), p


def prefix_loss(w):
    """Prefix score from direct recording, pair count, low coordinates."""
    D = [1]
    e = 0
    for a, b in w:
        n = len(D)
        k = n - 1
        c = 2 * k - D.index(a) - D.index(b)
        values = sorted([a + u for u in D if u < b] + [b + u for u in D if u < a])
        forced = max(
            [0] + [j - s + sum(d <= s for d in D) for j, s in enumerate(values, 1)]
        )
        e += max(c + forced, 2 * k - (a + b - 1 - n), 2 * k - n * (n - 1) // 2)
        D.append(a + b)
    return e


def choose_widths(total, levels, split):
    """Minimize the sum of b_i(b_i-1+w_i), b_i>=2.

    A level directly preceding a neighbor level has width exactly two.
    split is the number of blocks before or at the delayed operand.
    """
    weights = [int(t != "D") + int(i >= split) for i, t in enumerate(levels)]
    b = [2] * len(levels)
    free = [i for i in range(len(b)) if i + 1 == len(b) or levels[i + 1] != "N"]
    for _ in range(total - sum(b)):
        i = min(free, key=lambda j: 2 * b[j] + weights[j])
        b[i] += 1
    cost = sum(u * (u - 1 + w) for u, w in zip(b, weights))
    return tuple(b), cost


def extend_hull(hull, n, height):
    """At future sizes x=n,n+1,... add the line H + n(n-1)/2 - nx."""
    at_n = height - n * (n + 1) // 2
    return tuple(min(y, at_n - n * i) for i, y in enumerate(hull))


def width_score(n, old, h, kind, delayed, b, hull):
    """Loss including delayed readout cost and all earlier quadratic cuts."""
    # If a cut has n0 old positive registers, height H0, then all pairs
    # except the (n-n0)(n-n0+1)/2 newest pairs have degree <= old+H0.
    cut = old - n + n * (n + 1) // 2 + hull[0]
    q = min(n * (n - 1) // 2 + 1, h - n, cut)
    if b > q:
        return None
    u = int(kind != "D")
    return b * (b - 1 + u + int(delayed) + max(0, 2 * n - 2 - u - q + b))


def optimize(total, prefix, heads, levels, split):
    """Exact optimization of the corrected width score at fixed heads.

    If the marginal-cost minimum has no rank correction, it is optimal.
    Otherwise keep the cost by consumed width and lower envelope of the
    earlier cuts on the remaining integer sizes.
    """
    n = len(prefix) + 1
    # The input cut (1,1) supplies the first line x -> 1-x.
    initial = tuple(1 - x for x in range(n, n + total + 1))
    for j, (a, b) in enumerate(prefix, 2):
        initial = tuple(
            min(y, a + b + j * (j - 1) // 2 - j * x) for x, y in enumerate(initial, n)
        )

    b, unconstrained = choose_widths(total, levels, split)
    count, hull, cost = n, initial, 0
    for i, u in enumerate(b):
        v = width_score(count, heads[i], heads[i + 1], levels[i], i >= split, u, hull)
        if v is None:
            break
        cost += v
        count += u
        hull = extend_hull(hull[u:], count, heads[i + 1])
    else:
        if cost == unconstrained:
            return cost, b

    best = {(0, initial): (0, ())}
    for i, kind in enumerate(levels):
        nxt = {}
        for (used, hull), (prev, history) in best.items():
            top = total - used - 2 * (len(levels) - i - 1)
            if i + 1 < len(levels) and levels[i + 1] == "N":
                top = 2
            for u in range(2, top + 1):
                extra = width_score(
                    n + used, heads[i], heads[i + 1], kind, i >= split, u, hull
                )
                if extra is None:
                    break
                row = (prev + extra, history + (u,))
                key = (used + u, extend_hull(hull[u:], n + used + u, heads[i + 1]))
                if key not in nxt or row < nxt[key]:
                    nxt[key] = row
        best = nxt
    return min((row for (used, _), row in best.items() if used == total), default=None)


def plans(m):
    for prefix, p in prefixes(m):
        gap = prefix[-1][1]
        for special in (0, 1):
            w = prefix + (((p, p),) if special else ())
            avail = m - len(w) - 1
            penalty = prefix_loss(w)
            for t in range(1, avail // 2 + 1):
                for tail in product("DN" if gap == 1 else "D", repeat=t - 1):
                    levels = ("S" if special else "D") + "".join(tail)
                    heads = [p * (1 + special)]
                    for l in levels:
                        h = 3 * p if l == "S" else 2 * heads[-1] - int(l == "N")
                        heads.append(h)
                    for split in range(special, t + 1):
                        r = heads[-1] + heads[split]
                        if r > m * m + 1 - penalty:
                            continue
                        optimal = optimize(avail, w, heads, levels, split)
                        if optimal is None:
                            continue
                        cost, widths = optimal
                        if r + penalty + cost <= m * m + 1:
                            yield r, penalty + cost, w, levels, widths, t - split


def gates_for(plan):
    """Physical register indices, without eliminating the parallel differences."""
    r, _, w, levels, widths, lag = plan
    tags = [1]
    gates = []

    def factor(h):
        return h, tuple(j for j, d in enumerate(tags) if d < tags[h])

    for a, b in w:
        gates.append((factor(tags.index(a)), factor(tags.index(b)), None))
        tags.append(a + b)
    heads = [len(tags) - 1]
    for t, width in zip(levels, widths):
        high = heads[-1]
        second = high if t == "D" else high - 1 if t == "S" else high + 1
        if t == "N" and tags[second] != tags[high] - 1:
            raise ArithmeticError("neighbor unavailable")
        a, b = factor(high), factor(second)
        z = tags[high] + tags[second]
        first = len(tags)
        for k in range(width):
            gates.append((a, b, first if k else None))
            tags.append(z - int(k > 0))
        heads.append(first)
    gates.append((factor(heads[-1]), factor(heads[-1 - lag]), None))
    if tags[heads[-1]] + tags[heads[-1 - lag]] != r:
        raise ArithmeticError("bad terminal degree")
    return gates


def verify(plan, prime=65537):
    """Rank by reverse mode at all x=0,...,r, independent of coefficient jets."""
    r = plan[0]
    if prime not in (257, 65537) or prime <= r:
        raise ValueError("larger supported prime required")
    seed = 1

    def draw():
        nonlocal seed
        seed = seed * 48271 % 2147483647
        return seed % prime

    def line(form):
        h, labels = form
        return [(h, 1)] + [(j, draw()) for j in labels]

    circuit = [(line(a), line(b), sub) for a, b, sub in gates_for(plan)]
    out = [draw() for _ in range(len(circuit) + 1)]

    def row(x):
        V = [x]
        tape = []
        for A, B, sub in circuit:
            u, v = (sum(V[j] * c for j, c in T) % prime for T in (A, B))
            V.append((u * v - (V[sub] if sub else 0)) % prime)
            tape.append((u, v, A, B, sub))
        J = [1] + V
        adj = out[:]
        for k in reversed(range(len(tape))):
            u, v, A, B, sub = tape[k]
            d = adj[k + 1]
            if sub:
                adj[sub] = (adj[sub] - d) % prime
            for T, h in ((A, v), (B, u)):
                c = d * h % prime
                for i, (j, a) in enumerate(T):
                    adj[j] = (adj[j] + c * a) % prime
                    if i:
                        J.append(c * V[j] % prime)
        return J

    basis = {}
    for x in range(r + 1):
        J = row(x)
        for j in range(len(J)):
            if not J[j]:
                continue
            if j in basis:
                h = J[j]
                J[j:] = [(v - h * b) % prime for v, b in zip(J[j:], basis[j])]
            else:
                s = pow(J[j], -1, prime)
                basis[j] = [v * s % prime for v in J[j:]]
                break
    return len(J), len(basis)


def find(m, max_trials=12):
    candidates = sorted(plans(m), key=lambda plan: (-plan[0], plan[1]))
    for i, plan in enumerate(candidates[:max_trials], 1):
        n, rank = verify(plan)
        if rank == plan[0] + 1:
            print(m, "trial", i, "columns", n, "rank", rank, "plan", plan, flush=True)
            return plan
    print(m, "no match within trial budget")


if __name__ == "__main__":
    for m in map(int, argv[1:]) if len(argv) > 1 else [13, 14]:
        find(m)
