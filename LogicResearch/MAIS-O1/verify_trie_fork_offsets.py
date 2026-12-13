"""Exact finite replay for TRIE-FORK-OFFSETS.md.

The giant ordinary word nodes store their lengths and child origins.
The test walks each numerical address through those actual joins.
"""
from collections import Counter, defaultdict
from itertools import product
from random import Random

from verify_right_turn_tables import decomposition

stats = Counter()
rng = Random(829110)


def symbols(rules, root, pos, end):
    right, pieces, visits = decomposition(rules, root, pos, end)
    digits = [0]*len(rules)
    for i in visits:
        digits[i] = 2 if i in right else 1
    return digits, pieces


class Patterns:
    def __init__(self, k, b, boundaries):
        self.k = k
        width = b*b
        self.last = min(k+b, (k//width+1)*width-1)
        self.words = {}
        for h in range(k+1, self.last+1):
            end = boundaries.get(h)
            if end is not None and end[k] == 2:
                self.words[h] = tuple(end[k+1:h])+(1,)
        self.moves = {}
        for i in range(self.last, k, -1):
            for v in self.states(i+1):
                viable = [j for j in self.words if i < j <= v and
                          self.words[j][i-k:] == self.words[v][i-k:j-k]]
                for digit in range(4):
                    remaining = [j for j in viable if self.words[j][i-k-1] == digit]
                    if i in self.words and digit == 1:
                        remaining.append(i)
                    self.moves[i, v, digit] = max(remaining, default=0)
        assert len(self.moves) <= 4*b*(b+1)

    def states(self, i):
        return [0]+[h for h in self.words if h >= i]

    def check(self, seq):
        v = 0
        for i in range(self.last, self.k, -1):
            v = self.moves[i, v, seq[i-self.k-1]]
        direct = [h for h, w in self.words.items() if seq[:len(w)] == w]
        assert v == max(direct, default=0)
        stats['reverse scans'] += 1
        return v, direct


class Table:
    def __init__(self, b, rules, words, patterns, labels, stride):
        self.b, self.B = b, b*b
        self.n, self.K = len(rules), stride
        assert self.n % self.B == 0
        self.bits = (b**3).bit_length()-1
        self.width = 2*self.B+self.bits
        self.digits = self.n//self.B*self.width
        self.origins = [0, 8, 21]
        self.H = 25+stride*max(map(len, words))
        self.weight = [0 if not rule else
                       stride*rule[1]+rng.randint(0, 10)*self.H for rule in rules]
        self.lift = {}
        offsets = defaultdict(set)
        for (k, h), names in labels.items():
            for r, name in enumerate(names):
                t = words[rules[k][2]].index(name)
                offsets[k, r].add(t)
                self.lift[k, h, r] = self.K*t+self.H*rng.randint(0, 10)
        stats['same slot distinct offsets'] += sum(len(v) > 1 for v in offsets.values())
        self.extra = sum(self.lift.values())
        self.S = self.extra + sum(self.weight)
        self.F = self.H*(self.S+1)
        self.J = self.F+self.S
        self.groups = [self.group(g, patterns) for g in range(self.n//self.B)]
        assert all(node[0] == self.J << self.digits for node in self.groups)
        self.pad = self.K << (self.n+1)
        self.period = self.pad+sum(node[0] for node in self.groups)
        self.f, self.right = [], []
        for i, rule in enumerate(rules):
            if rule is None:
                self.f.append(0)
                self.right.append(0)
                continue
            l, _, r = rule
            power = self.J << self.lowbit(i)
            self.f.append(self.f[l]+power)
            e = 2*power
            self.right.append(self.period+e+self.f[r]-self.f[i])
            comp = self.f[i]+(self.period-e)+(self.period-self.f[r])
            assert comp >= 0 and self.right[i] >= 0
            assert self.right[i]+comp == 3*self.period

    def lowbit(self, i):
        return (i//self.B)*self.width+2*(i % self.B)

    def group(self, selected, patterns):
        def bit(left, right, level, reserve, weight, paid):
            assert left[0] == right[0] == (self.J << level)-reserve
            assert 0 <= paid <= weight <= reserve
            origin = weight+left[0]+reserve-paid
            stats['binary joins'] += 1
            return (origin+right[0]+paid, weight, left, origin, right)

        def slot(i, reserve, paid, nodes):
            level = self.lowbit(i)
            p, q, r, t = nodes
            first = bit(p, q, level, reserve, 0, 0)
            second = bit(r, t, level, reserve, 0, 0)
            return bit(first, second, level+1, reserve, self.weight[i], paid)

        reserve = self.S
        node = (self.F,)
        for g in range(self.n//self.B):
            if g == selected:
                variants = []
                for k in range(g*self.B, (g+1)*self.B):
                    auto = patterns[k]
                    for r in range(self.b):
                        temp, rem = node, reserve
                        for i in range(g*self.B, k+1):
                            temp = slot(i, rem, 0, [temp]*4)
                            rem -= self.weight[i]
                        # One unary version for each possible last state.
                        lower = {}
                        for h in auto.states(k+1):
                            value = self.lift.get((k, h, r), 0)
                            assert 0 <= value <= self.extra <= rem
                            lower[h] = (temp[0]+self.extra, self.extra-value, temp, h)
                            stats['padding variants'] += 1
                        rem -= self.extra
                        for i in range(k+1, auto.last+1):
                            lower = {v: slot(i, rem, self.weight[i],
                                             [lower[auto.moves[i, v, sym]]
                                              for sym in range(4)])
                                     for v in auto.states(i+1)}
                            rem -= self.weight[i]
                        temp = lower[0]
                        for i in range(auto.last+1, (g+1)*self.B):
                            temp = slot(i, rem, self.weight[i], [temp]*4)
                            rem -= self.weight[i]
                        variants.append(temp)
                reserve = rem
            else:
                for i in range(g*self.B, (g+1)*self.B):
                    node = slot(i, reserve, self.weight[i] if g > selected else 0,
                                [node]*4)
                    reserve -= self.weight[i]
                variants = [node]
            for offset in range(self.bits):
                if g != selected:
                    variants *= 2
                level = g*self.width+2*self.B+offset
                variants = [bit(x, y, level, reserve, 0, 0)
                            for x, y in zip(variants[::2], variants[1::2], strict=True)]
            node, = variants
        assert reserve == 0
        return node

    def read(self, digits, v, p, k, h, r, origin, rules, t, target):
        g = k//self.B
        a = sum(x << self.lowbit(i) for i, x in enumerate(digits))
        spare = self.width*g+2*self.B
        choice = self.b*(k % self.B)+r
        assert (a >> spare) % (1 << self.bits) == 0
        d1 = a+(choice << spare)
        node = self.groups[g]
        start = self.pad+g*node[0]
        row = self.f[v]+self.S+origin-self.K*p
        col = start+(self.J << spare)*choice+self.K*rules[k][1]
        assert row+col >= 0
        path = sum(self.right[i] for i, sym in enumerate(digits) if sym == 2)
        assert path+self.f[v] == self.J*a+self.period*digits.count(2)
        addr = row+col+path
        assert 0 <= addr < (self.n+2)*self.period
        addr = addr % self.period-start
        assert addr == self.J*d1+self.S+origin+self.K*(rules[k][1]-p)
        state = None
        while len(node) != 1:
            assert 0 <= addr < node[0]
            if len(node) == 4:
                assert state is None
                state = node[3]
                addr -= node[1]
                node = node[2]
            else:
                side = 3 if addr >= node[3] else 1
                addr -= node[side]
                node = node[side+1]
        assert state == h and 0 <= addr < self.F
        expected = origin+self.K*target
        assert expected < self.H and addr % self.H == expected
        excess = sum(self.weight[i]-self.K*rules[i][1]
                     for i in range(k+1, self.n) if digits[i] == 2)
        assert addr == expected + self.lift[k, h, r]-self.K*t+excess
        stats['dense image reads'] += 1
        stats['nonzero label slots'] += r != 0
        stats['higher right turns'] += 2 in digits[k+1:]
        stats['interior starts'] += p != 0


def check(b, rules, words, jobs):
    boundary = {i: symbols(rules, rule[0], rule[1]-1, rule[1])[0]
                for i, rule in enumerate(rules) if rule is not None}
    patterns = [Patterns(k, b, boundary) for k in range(len(rules))]
    for auto in patterns:
        for seq in product(range(4), repeat=auto.last-auto.k):
            auto.check(seq)
    labels = defaultdict(set)
    cases = []
    for v, p, q in jobs:
        digits, pieces = symbols(rules, v, p, q)
        for (h, _, _), (k, left, end) in zip(pieces, pieces[1:]):
            if h-k > b or h//(b*b) != k//(b*b):
                continue
            fresh = set(words[v][left:end])-set(words[v][p:left])-{0}
            if len(fresh) > b:
                continue
            auto = patterns[k]
            actual, matches = auto.check(tuple(digits[k+1:auto.last+1]))
            assert actual == h
            stats['multiple matching neighbors'] += len(matches) > 1
            assert words[v][left:end] == words[rules[k][2]][:end-left]
            labels[k, h].update(fresh)
            assert len(labels[k, h]) <= b
            for lab in fresh:
                t = words[rules[k][2]].index(lab)
                target = words[v][p:q].index(lab)
                assert left-p+t == target
                cases.append((digits, v, p, k, h, lab, t, target))
    ordered = {pair: sorted(labs) for pair, labs in labels.items()}
    if not cases:
        return
    table = Table(b, rules, words, patterns, ordered, rng.choice((1, 3, 7)))
    for digits, v, p, k, h, lab, t, target in cases:
        r = ordered[k, h].index(lab)
        for origin in table.origins:
            table.read(digits, v, p, k, h, r, origin, rules, t, target)
    stats['tables'] += 1


def main():
    # At redundant cuts 5 and 6 both endpoint patterns for k=4 match.
    # The contributing ancestor is 6.
    check(2, [None]*4+[(0, 1, 1), (4, 2, 0), (5, 2, 3), None],
          [[2], [1], [0], [3], [2, 1], [2, 1, 2], [2, 1, 3], [0]],
          [(6, 0, 3)])
    for b in (2, 4):
        for _ in range(24):
            rules = [None]*8
            words = [[j] for j in range(8)]
            for i in range(8, 4*b*b):
                left = i-1 if rng.randrange(5) else rng.randrange(i)
                right = rng.randrange(i)
                n = len(words[left])
                cut = n if rng.randrange(3) else rng.randint(1, n)
                if cut+len(words[right]) > 5000:
                    right = rng.randrange(8)
                rules.append((left, cut, right))
                words.append(words[left][:cut]+words[right])
            jobs = []
            for _ in range(100):
                v = rng.randrange(8, len(words))
                p, q = sorted(rng.sample(range(len(words[v])+1), 2))
                jobs.append((v, p, q))
            check(b, rules, words, jobs)
    assert all(stats[k] > 0 for k in ("multiple matching neighbors", "nonzero label slots",
                                       "higher right turns", "same slot distinct offsets"))
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
