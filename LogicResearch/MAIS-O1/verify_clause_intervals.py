"""Exact clause replay for small interval comparisons. No PA kernel is used."""
from collections import Counter
from itertools import product

stats = Counter()


class Circuit:
    def __init__(self, inputs):
        self.n = inputs
        self.gates = []
        self.clauses = []

    def gate(self, f, a, b):
        z = self.n+len(self.gates)+1
        self.gates.append((f, a, b))
        # Exclude each violating triple. The input variables may coincide.
        for x, y in product((0, 1), repeat=2):
            self.clauses.append((-a if x else a, -b if y else b, z if f(x, y) else -z))
        return z

    def encode(self, z):
        triples = self.clauses+[(z, z, z)]
        return ';'.join(','.join(('-' if x < 0 else '+')+bin(abs(x))[2:]
                                 for x in triple) for triple in triples)

    def run(self, k):
        values = [None]+[(k >> i) & 1 for i in range(self.n)]
        for f, a, b in self.gates:
            values.append(int(f(values[a], values[b])))
        return values


def decode(word):
    return [tuple(int(token, 2) for token in clause.split(','))
            for clause in word.split(';')]


def holds(triple, values):
    return any(bool(values[abs(lit)]) == (lit > 0) for lit in triple)


def local_truth_tables():
    for vector in product((0, 1), repeat=4):
        for b in (1, 2):
            g = Circuit(2)
            f = lambda x, y: vector[2*x+y]
            z = g.gate(f, 1, b)
            clauses = decode(g.encode(z))[:-1]
            for x, y, out in product((0, 1), repeat=3):
                assignment = [None, x, y, out]
                assert all(holds(c, assignment) for c in clauses) == (out == f(x, assignment[b]))
                stats['gate assignments'] += 1


def finite_ranges():
    for b in range(2, 10):
        for j in range(1, b):
            for possible in (True, False):
                g = Circuit(b+1)
                # Range [2**j, 2**b] on an unsigned b+1 bit input.
                anylow = anyhigh = parity = 1
                for i in range(2, b+1):
                    anylow = g.gate(int.__or__, anylow, i)
                    parity = g.gate(int.__xor__, parity, i)
                anyhigh = j+1
                for i in range(j+2, b+2):
                    anyhigh = g.gate(int.__or__, anyhigh, i)
                atmost = g.gate(lambda x, y: not (x and y), b+1, anylow)
                within = g.gate(int.__and__, anyhigh, atmost)
                # Either test low bit parity, or test an out-of-range overflow.
                overflow = g.gate(int.__and__, b+1, anylow)
                z = g.gate(int.__and__, within, parity if possible else overflow)
                clauses = decode(g.encode(z))
                witnesses = []
                for k in range(2**(b+1)):
                    vals = g.run(k)
                    result = all(holds(c, vals) for c in clauses)
                    target = bool((k % 2**b).bit_count() % 2) if possible else k > 2**b
                    assert result == ((2**j <= k <= 2**b) and target)
                    stats['input checks'] += 1
                    if result:
                        witnesses.append(k)
                assert bool(witnesses) == possible
                stats['interval queries'] += 1


def pricing():
    for D in range(1, 36):
        r = D+2
        for t in range(max(12, D), max(12, D)+16):
            j = t*r
            b = 1 << (j//r)
            assert b > j
            assert (b+j+1)**D < (1 << j)
            stats['exponent comparisons'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    local_truth_tables()
    finite_ranges()
    pricing()
    print(dict(stats))
