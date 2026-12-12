"""Finite replay of SPARSE-EVENT-DIFFERENCES.md. No PA proof files."""
from collections import Counter
from itertools import product
from random import Random

from verify_interval_rank_routing import route

OFF, ON = -1, -2


def active(label, mask):
    return label == ON or (label >= 0 and bool(mask >> label & 1))


def literal(x, y, mask):
    bit = 0
    for left, right in zip(x, y, strict=True):
        for name, value, _ in (left, right):
            if active(name, mask):
                return True, bit ^ value
        bit ^= left[2]
    return False, bit


def project(word, R, phi):
    recent, out = [], []
    for index, (name, bit, flip) in enumerate(word):
        keep = name != OFF and name not in recent
        if name != OFF:
            if name in recent:
                recent.remove(name)
            recent.insert(0, name)
            del recent[R:]
        if keep or flip != phi:
            out.append((index, name if keep else OFF, bit if keep else 0, flip ^ phi))
    return out


def shape(records):
    return tuple((p-records[0][0], lab, value, flip) for p, lab, value, flip in records)


def factors(word, h, R, phi):
    records = project(word, R, phi)
    return {shape(records[j:j+h]) for j in range(len(records)+1-h)}


class Blocks:
    def __init__(self, h, R, phi, stats):
        self.h, self.R, self.phi, self.stats = h, R, phi, stats
        self.ids = {(): 0}
        self.shapes = [()]

    def partitions(self, word, side, words=None):
        if words is None:
            groups = [project(word, self.R, self.phi if side == 0 else 0)]
        else:
            groups, seen, offset = [], set(), 0
            for token in words:
                if token not in seen:
                    seen.add(token)
                    records = project(token, len(token), self.phi if side == 0 else 0)
                    groups.append([(p+offset, t, b, d) for p, t, b, d in records])
                offset += len(token)
            assert offset == len(word)
        blocks = []
        chunks = [row[i:i+self.h] for row in groups for i in range(0, len(row), self.h)]
        for i, chunk in enumerate(chunks):
            payload = shape(chunk)
            if payload not in self.ids:
                self.ids[payload] = len(self.shapes)
                self.shapes.append(payload)
            lo = chunk[0][0] if i else 0
            hi = chunks[i+1][0][0] if i+1 < len(chunks) else len(word)
            blocks.append((lo, hi, self.ids[payload], chunk[0][0]))
        return blocks or [(0, len(word), 0, 0)]

    def job(self, x, y, parts=(None, None)):
        n = min(len(x), len(y))
        x, y = x[len(x)-n:], y[len(y)-n:]
        left, right = self.partitions(x, 0, parts[0]), self.partitions(y, 1, parts[1])
        pieces = []
        parity = 0
        for l, r in product(left, right):
            lo, hi = max(l[0], r[0]), min(l[1], r[1])
            if lo >= hi:
                continue
            a, b = self.shapes[l[2]], self.shapes[r[2]]
            def bounds(row, origin):
                return (sum(pos+origin < lo for pos, *_ in row),
                        sum(pos+origin < hi for pos, *_ in row))
            ar, br = bounds(a, l[3]), bounds(b, r[3])
            shift = r[3]-l[3]
            diffs = [t-u for (t, *_), (u, *_) in product(a, b)]
            lt = sum(v < shift for v in diffs)
            le = sum(v <= shift for v in diffs)
            desc = ((l[2], ar, l[3] % 2), (r[2], br, r[3] % 2), lt, le, parity)
            pieces.append(desc)
            parity ^= sum(entry[3] for entry in a[slice(*ar)]) % 2
        assert len(pieces) <= len(left)+len(right)
        miss = parity ^ ((n % 2)*self.phi)
        assert miss == sum(entry[2] for entry in x) % 2
        self.stats["overlap pieces"] += len(pieces)
        return x, y, pieces, miss, parts[0] is not None

    def prepare(self):
        values = sorted({u[0]-v[0] for row in self.shapes for u, v in product(row, repeat=2)})
        ranks = {v: i for i, v in enumerate(values)}
        self.table = []
        for shape_word in self.shapes:
            diffs = [[ranks[u[0]-v[0]] for v in shape_word] for u in shape_word]
            data = [(p % 2, label, value, flip) for p, label, value, flip in shape_word]
            self.table.append((diffs, data))

    def solve(self, piece, a, b, constant):
        left, right, lt, le, parity = piece
        idx = lambda row, pair: next((i for i in range(*pair[1]) if row[1][i][1]), None)
        x, y = idx(a, left), idx(b, right)
        assert x is not None or y is not None
        ranks = {}
        if y is not None:
            columns = ([] if x is None else [x]) if constant else range(*left[1])
            for i in columns:
                ranks[i] = sum(A[i] < B[y] for A, B in product(a[0], b[0]))
        if y is None or (x is not None and ranks[x] < le):
            before = range(left[1][0], x)
            coord, _, value, _ = a[1][x]
            coord ^= left[2]
            self.stats["left wins"] += 1
            if y is not None and ranks[x] >= lt:
                self.stats["simultaneous hits"] += 1
        else:
            before = [] if constant else [i for i in range(*left[1]) if ranks[i] < lt]
            coord, _, value, _ = b[1][y]
            coord ^= right[2]
            self.stats["right wins"] += 1
        bit = value ^ parity ^ (coord*self.phi)
        return bit ^ (sum(a[1][i][3] for i in before) % 2)

    def check(self, jobs, mask):
        records, flags = [], {}
        for i, (diffs, data) in enumerate(self.table):
            row = [(t, active(x, mask), v, f) for t, x, v, f in data]
            records.append((diffs, row))
            for lo in range(len(row)+1):
                hit = False
                flags[i, (lo, lo)] = hit
                for j in range(lo, len(row)):
                    hit |= row[j][1]
                    flags[i, (lo, j+1)] = hit

        requests, wins = [], []
        for _, _, pieces, _, _ in jobs:
            win = next((piece for piece in pieces if any(
                flags[i, bounds] for i, bounds, _ in piece[:2])), None)
            wins.append(win)
            requests.extend([0, 0] if win is None else [win[0][0], win[1][0]])
        result = route(records, requests)
        for j, (x, y, _, miss, constant) in enumerate(jobs):
            if wins[j] is None:
                got = (False, miss)
                self.stats["misses"] += 1
            else:
                got = (True, self.solve(wins[j], result[2*j], result[2*j+1], constant))
            assert got == literal(x, y, mask)
            self.stats["queries"] += 1


def main():
    stats, rng = Counter(), Random(902711)
    for h, R, phi in product((1, 2, 4, 7), (0, 1, 2, 5), range(2)):
        system = Blocks(h, R, phi, stats)
        roots = []
        for side in range(2):
            f = phi if not side else 0
            words = [[], *[[(label, rng.randrange(2), rng.randrange(2) if side == 0 else 0)]
                           for label in range(-2, 4)]]
            universe = set().union(*(factors(w, h, R, f) for w in words))
            for i in range(42):
                a, b = rng.choices(words, k=2)
                if i % 3 == 0:
                    b = words[-1]
                w = a[:rng.randrange(len(a)+1)]+b
                patterns = factors(w, h, R, f)
                assert len(patterns-universe) <= h*(R+1)
                for offset in range(len(w)+1):
                    assert len(factors(w[offset:], h, R, f)-patterns) <= h*R
                    stats["suffix starts"] += 1
                universe |= patterns
                words.append(w)
                stats["grammar joins"] += 1
            base = words[-1][:]
            for _ in range(5):
                base += rng.choice(words[1:7])
                base = base+base
            roots.append(words+[[*base], base[:-1]])
        jobs = [system.job(x, y) for x, y in product(roots[0][-2:], roots[1][-2:])]
        jobs.extend(system.job(rng.choice(roots[0]), rng.choice(roots[1])) for _ in range(40))
        system.prepare()
        for mask in range(16):
            system.check(jobs, mask)
    for h, phi in product((1, 2, 4, 7), range(2)):
        system = Blocks(h, 0, phi, stats)
        jobs = []
        dictionaries = [
            [tuple((rng.randrange(-1, 4), rng.randrange(2), flip) for _ in range(n))
             for n in (1, 5, 9, 13, 19)]
            for flip in (phi, 0)]
        for _ in range(32):
            parts = [rng.choices(words, k=16) for words in dictionaries]
            n = max(sum(map(len, row)) for row in parts)
            for row, flip in zip(parts, (phi, 0), strict=True):
                row.insert(0, ((OFF, 0, flip),)*(n-sum(map(len, row))))
            x, y = [[letter for token in row for letter in token] for row in parts]
            jobs.append(system.job(x, y, parts))
        system.prepare()
        for mask in range(16):
            system.check(jobs, mask)
            stats["word dictionary queries"] += len(jobs)
    assert stats["simultaneous hits"] and stats["misses"]
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
