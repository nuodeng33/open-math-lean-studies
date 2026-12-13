"""Toy literal implication counts and charges only, not a model of PA."""
from collections import Counter
from fractions import Fraction

stats = Counter()
alphabet = '()>a012+xv*='
width = 4
enc = {c: f"{i:0{width}b}" for i, c in enumerate(alphabet)}


def marked(w):
    assert all(c in enc for c in w)
    return '1'+''.join(enc[c] for c in w)


def countdown(code, value):
    # Left-aligned fixed blocks. Cost counts the tally and borrow traces.
    assert code.startswith("1")
    cost = len(code)
    for j in range(1, len(code)-width+1, width):
        if value and code[j:j+width] == enc['>']:
            cost += 1+2*((value & -value).bit_length()-1)
            value -= 1
    return value == 0, cost


def num(n):
    w = "1"
    for x in bin(n)[3:]:
        w = f"(+(*2{w}){x})"
    return w


def imp(a, b):
    return f"(>{a}{b})"


def tests():
    e = '(=00)'
    for i in range(1, 192):
        # A surrogate G with fixed logical shape. Its semantic content is irrelevant.
        free = imp('(=v1)', imp(e, e))
        instance = free.replace('v', num(i))
        assert instance.count('>') == free.count('>')
        stats['numeral substitutions'] += 1
        p, t = instance, e
        for _ in range(i):
            p, t = imp(e, p), imp(e, t)
        for w in (p, t, imp(p, t), imp(t, p)):
            code = marked(w)
            for h in (0, i-1, i, i+1, w.count('>'), w.count('>')+1):
                ok, cost = countdown(code, h)
                assert ok == (h <= w.count('>'))
                assert cost <= len(code)+3*h
                stats['threshold checks'] += 1
            assert w.count('>') >= min(p.count('>'), t.count('>'))
        for exponent in (0, 1, 2, 5, 11):
            f = (i+2)**exponent
            cutoff = (i+2)**2*(1+f)
            assert Fraction(f, cutoff) < Fraction(1, (i+2)**2)
            assert (i+1)*(i+f+2).bit_length() < cutoff
            stats['charge comparisons'] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    tests()
    print(dict(stats))
