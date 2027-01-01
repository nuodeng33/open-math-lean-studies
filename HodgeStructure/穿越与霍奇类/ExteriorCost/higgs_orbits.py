"""D238. Integer checks after the elementary bound d <= 840."""
from math import gcd

def has_gap(d):
    return any(gcd(d, j) == 1 for j in range((d + 5) // 6, d // 4 + 1))

def missing(e):
    q = 12 * e
    pair = {(3*e + i) % q for i in range(1, 6*e)}
    other = {(2*e - i) % q for i in range(1, 4*e)}
    assert pair.isdisjoint(other)
    return sorted(set(range(q)) - pair - other)

if __name__ == '__main__':
    residual = [d for d in range(1, 841) if not has_gap(d)]
    assert residual == [1, 2, 3, 7, 8, 10, 12, 15, 18, 20, 42]
    for e in range(1, 181):
        assert missing(e) == list(range(2*e, 3*e + 1)) + list(range(9*e, 10*e + 1))
    print('residual orders', residual)
    print('low-degree endpoint consistency', 180)
