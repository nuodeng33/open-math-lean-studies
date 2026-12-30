"""Exact length counts for relative products of the Kummer labels.

For one linear action, bit u records reachability of the quadratic part u.
All 16 linear signs are free for every nonempty product.
"""
from words import dual, phases
from kummer_packets import packet, points, quad

if not __debug__:
    raise RuntimeError("Run without -O.")

FULL = (1 << 64)-1
LOW = [sum(1 << i for i in range(64) if not (i >> j & 1)) for j in range(6)]


def translate(bits, u):
    """Bit i goes to position (i xor u)."""
    while u:
        m = u & -u
        u ^= m
        a = LOW[m.bit_length()-1]
        bits = ((bits & a) << m) | ((bits >> m) & a)
    return bits


def generators():
    out = []
    for v, A in packet().items():
        t = tuple(dual(A, x) for x in points)
        inv = tuple(t.index(x) for x in points)
        phase = tuple(int(z < 0) for z in phases(v))
        out.append(((t, phase), (inv, tuple(phase[i] for i in inv))))
    return out


def step(prev, gen, inverse, mixed):
    out = {}
    for B, bits in prev.items():
        for p in gen:
            A, q = p[int(inverse)]
            C = tuple(A[i] for i in B)
            old = out.get(C, 0)
            if old == FULL:
                continue
            u = quad[sum(q[y] << i for i, y in enumerate(B))]
            out[C] = old | translate(bits, u) | (bits if mixed else 0)
    return out


def generate():
    for i in range(64):
        for j in range(64):
            assert translate(1 << i, j) == 1 << (i ^ j)
    sizes = [28, 323, 1988, 7092, 15120, 20160, 20160, 20160]
    pure = [28, 547, 7112, 60782, 336672, 1061908, 1288000, 1290240]
    both = [56, 1317, 16912, 125616, 523936, 1141560, 1290240]
    gen = generators()
    for mixed, counts in [(False, pure), (True, both)]:
        current = {points: 1}
        for i, expected in enumerate(counts):
            current = step(current, gen, i % 2 == 0, mixed)
            assert len(current) == sizes[i]
            assert sum(bits.bit_count() for bits in current.values()) == expected
        assert len(current) == 20160 and min(current.values()) == FULL
    print("113 PASS. 20160 linear actions, 64 quadratic parts, 16 free linear signs.")


if __name__ == "__main__":
    generate()
