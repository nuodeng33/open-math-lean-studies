"""Replay only nonnegative additions for SLACK-ADDITIONS.md."""
from random import Random


def build(edges, q, inv):
    m = len(edges)
    h = (32*(m+2)*inv-1).bit_length()
    width = m+5
    n = 1 << (width-1).bit_length()
    rules = []

    def add(i, j):
        rules.append((i, j))
        return len(rules)+1

    tree = [0]*(2*n)
    tree[n] = 1
    for i in range(1, width):
        tree[n+i] = add(tree[n+i-1], tree[n+i-1])
    for i in reversed(range(1, n)):
        tree[i] = add(tree[2*i], tree[2*i+1])

    def correction(*parts):
        x = sum(parts)
        assert 0 <= x < (1 << width)
        assert all(abs(t).bit_length()-((abs(t) & -abs(t)).bit_length()-1) <= h
                   for t in parts if t)
        before = len(rules)
        result, left = 0, 0
        while x:
            low = (x & -x).bit_length()-1
            x >>= low
            size = ((x+1) & -(x+1)).bit_length()-1
            left += low
            a, b = n+left, n+left+size
            while a < b:
                if a & 1:
                    result = add(result, tree[a])
                    a += 1
                if b & 1:
                    b -= 1
                    result = add(result, tree[b])
                a //= 2
                b //= 2
            x >>= size
            left += size
        assert len(rules)-before <= 3*h+8*n.bit_length()+16
        return result

    low, high = [0, 1], [0, 1]
    down, up = [0, 0], [0, 0]
    exact = [0, 1]
    for i, j in edges:
        a, b = low[i]+low[j], high[i]+high[j]
        x = exact[i]+exact[j]
        u = 1 << max(0, a.bit_length()-h)
        v = 1 << max(0, b.bit_length()-h)
        lo, hi = a//u*u, (b+v-1)//v*v
        low.append(lo)
        high.append(hi)
        down.append(add(add(down[i], down[j]), correction(low[i], low[j], -lo)))
        up.append(add(add(up[i], up[j]), correction(hi, -high[i], -high[j])))
        exact.append(x)
        assert 0 <= 4*inv*(x-lo) <= x and 0 <= 4*inv*(hi-x) <= x
    answers = []
    for i, j in q:
        a, b = exact[i], exact[j]
        assert (a-b)*inv >= a
        answers.append((add(add(down[i], up[j]), correction(low[i], -high[j])), a-b))
    replay = [0, 1]
    for i, j in rules:
        assert 0 <= i < len(replay) and 0 <= j < len(replay)
        replay.append(replay[i]+replay[j])
    assert all(replay[node] == target for node, target in answers)
    assert all(replay[d]+l == x == u-replay[p]
               for d, p, l, u, x in zip(down, up, low, high, exact, strict=True))
    return len(q), len(rules), sum(x != y for x, y in zip(low, high))


def checks():
    rng = Random(793910)
    totals = []
    for m in (36, 93, 257, 711):
        edges, seq = [], [0, 1]
        for k in range(m):
            i = k+1
            j = rng.choice((i, i, rng.randrange(i+1), 1))
            edges.append((i, j))
            seq.append(seq[i]+seq[j])
        for inv in (1, 2, 4, 19, 2048):
            q = [(0, 0), (m+1, 0)]
            if inv > 1:
                q.append((m+1, 1))
            for _ in range(300):
                i = rng.randrange(m+2)
                j = rng.randrange(i+1)
                if (seq[i]-seq[j])*inv >= seq[i]:
                    q.append((i, j))
            totals.append(build(edges, q, inv))
    print("requests, nonnegative edges, distinct rounded endpoints",
          tuple(map(sum, zip(*totals))))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    checks()
