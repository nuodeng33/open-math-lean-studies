"""Small circuit substitution and residue-trace checks for the O1 reuse note.
The finite second circuit is a balanced adder tree, not the asymptotic
Harvey--van der Hoeven family. No PA proof-file generation is attempted.
"""
from math import lcm


class Circuit:
    def __init__(self, w):
        self.w = w
        self.gates = []

    def gate(self, op, *args):
        key = 2*self.w+1+len(self.gates)
        assert all(0 <= a < key for a in args)
        self.gates.append((op, args))
        return key

    def add(self, a, b):
        bits, carry = [], 0
        for x, y in zip(a, b):
            t = self.gate("xor", x, y)
            bits.append(self.gate("xor", t, carry))
            carry = self.gate("or", self.gate("and", x, y), self.gate("and", t, carry))
        return bits

    def product(self, tree):
        w = self.w
        rows = []
        for s in range(w):
            rows.append([0]*s + [self.gate("and", 1+i, 1+w+s) for i in range(w)] + [0]*(w-s))
        if tree:
            while len(rows) > 1:
                rows = [self.add(rows[i], rows[i+1]) if i+1 < len(rows) else rows[i]
                        for i in range(0, len(rows), 2)]
            self.outputs = rows[0]
        else:
            acc = [0]*(2*w)
            for row in rows:
                acc = self.add(acc, row)
            self.outputs = acc
        return self

    def evaluate(self, x, y):
        values = [0]+[(a >> j) & 1 for a in (x, y) for j in range(self.w)]
        for op, (p, q) in self.gates:
            a, b = values[p], values[q]
            values.append(a ^ b if op == "xor" else (a & b if op == "and" else a | b))
        return sum(values[i] << j for j, i in enumerate(self.outputs))

    def named(self, slot, prefix):
        names = ["false"]+[f"bit({arg},T,{slot},{j})" for arg in "XY" for j in range(self.w)]
        defs = []
        for k, (op, (i, j)) in enumerate(self.gates):
            defs.append(f"{prefix}{k}={op}({names[i]},{names[j]})")
            names.append(f"{prefix}{k}")
        return defs, [names[x] for x in self.outputs]


def comparisons():
    count = 0
    for w in range(1, 7):
        ref, other = (Circuit(w).product(tree) for tree in (False, True))
        for x in range(1 << w):
            for y in range(1 << w):
                assert ref.evaluate(x, y) == other.evaluate(x, y) == x*y
                count += 1
        generic, outputs = other.named("@", "GEN_")
        for slot in range(20):
            pre = f"R{slot}_"
            defs, words = other.named(slot, pre)
            assert [d.replace("@", str(slot)).replace("GEN_", pre) for d in generic] == defs
            assert [d.replace("GEN_", pre) for d in outputs] == words
    print("exhaustive product assignments", count, "fresh circuit copies", 120)


def comparison_trace():
    # One integer represented by different digit alphabets and the wrong
    # final value as a negative control. All full products use one width.
    tests = 0
    for n in [1, 13, 205, 1029, 65521]:
        length = n.bit_length()+1
        lim = 2*(length+1)
        assert lcm(*range(1, lim+1)) > 2**length
        width = (2*lim+1).bit_length()
        circuit = Circuit(width).product(True)
        for candidate in [n, n+1]:
            match = True
            for z in range(2, lim+1):
                roots = []
                for value, base in [(n, 7), (candidate, 2)]:
                    digits = []
                    while value:
                        value, rem = divmod(value, base)
                        digits.append(rem)
                    a = 0
                    for digit in reversed(digits):
                        # Reduce both radix and additive digit before the slot.
                        p = circuit.evaluate(a, base % z)+digit % z
                        d, a = divmod(p, z)
                        assert 0 <= d < z and p == circuit.evaluate(d, z)+a
                        tests += 1
                    roots.append(a)
                match &= (roots[0] == roots[1])
            assert match == (candidate == n)
    print("modular reduction slots", tests, "with distinct-root negative controls")


if __name__ == "__main__":
    comparisons()
    comparison_trace()
