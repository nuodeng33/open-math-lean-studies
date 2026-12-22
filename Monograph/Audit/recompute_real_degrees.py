"""Independent reverse secant test for the unnormalised real product words.

Read direct Lean literals, reconstruct dyadic centers by a triangular solve,
then test both the saved slope bounds and fresh reverse enclosures. No
proposer or Lean build products are needed. Use Python 3.11+.
"""

import ast
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1] / "RealDegrees"
DATA = "889f5102d3469728f5de21d8634c551c7c4c101b50068549255c652e6203563e"
S = 1 << 80
RADIUS = 1 << 28
ETA = 256
ZERO = (0, 0)
ONE = (S, S)


def check(condition, *info):
    if not condition:
        raise ValueError(info)


def source_center(record):
    """Recover raw weights from prescribed coefficients at prior pivots."""
    m, r, heads, _, original = record
    coeff = iter(Q(x, 2**128) for x in original)
    raw = {1: [Q(0), Q(1)]}
    adjusted = []

    def solve(rhs):
        # The raw pivots form a unit triangular matrix on these rows.
        x = {}
        for d in sorted(rhs, reverse=True):
            check(raw[d][d] == 1, "leading term", d)
            x[d] = rhs[d] - sum(v * raw[j][d] for j, v in x.items())
        return x

    def readout(a):
        rhs = {d: next(coeff) for d in sorted(raw) if d < a}
        rhs[a] = Q(1)
        x = solve(rhs)
        adjusted.extend(x[d] for d in sorted(x) if d < a)
        result = [sum(v * raw[j][k] for j, v in x.items() if j >= k) for k in range(a+1)]
        check(all(result[d] == val for d, val in rhs.items()), a)
        return result

    for a, b in heads:
        check(a in raw and b in raw and a+b > max(raw), "bad head", a, b)
        left, right = readout(a), readout(b)
        raw[a+b] = [sum(left[j] * right[k-j] for j in range(max(0, k-b), min(k, a)+1))
                    for k in range(a+b+1)]
    check(next(coeff, None) is None and len(heads) == m and max(raw) == r, "word end")
    final = solve({d: Q(int(d == r)) for d in raw})
    adjusted.extend([0, *(final[d] for d in sorted(final))])
    return [round(t * S) for t in adjusted]


def literal(text, key):
    return re.search(rf'^def {key} : .*? := !(\[.*\])$', text, re.M)[1]


def interval_row(text, key, n):
    content = literal(text, key)[1:-1]
    cells = re.findall(r'(?:⟨-?\d+,-?\d+⟩|I\.point \(-?\d+\)|[01])', content)
    check(','.join(cells) == content and len(cells) == n, key)
    row = []
    for v in cells:
        digits = list(map(int, re.findall('-?[0-9]+', v)))
        if v in ('0', '1'):
            row.append((S*int(v),)*2)
        elif len(digits) == 1:
            row.append(tuple(digits*2))
        else:
            check(digits[0] <= digits[1], key)
            row.append(tuple(digits))
    return row


def parse(text, record):
    m, r, heads, _, _ = record
    n = r+1
    weights = json.loads(literal(text, 'weights'))
    check(weights == source_center(record), "center", r)
    move = json.loads(literal(text, 'moving').replace('none', 'null').replace('some ', ''))
    check(len(weights) == len(move), "parameters")
    check(sorted(i for i in move if i is not None) == list(range(n)), "active", r)
    word = re.search(r'word := (\[.*?\])\s+output := (\[.*?\])', text, re.S)
    forms = [ast.literal_eval(x.replace("none", "None").replace("some ", "")) for x in word.groups()]
    check(len(forms[0]) == m, r)
    degrees = [1, 0]
    indices = []
    for (l, h), pair in zip(forms[0], heads, strict=True):
        for form, a in zip((l, h), pair, strict=True):
            check([degrees[k] for k, _ in form] == sorted(j for j in degrees if 0 < j <= a), r)
            check([degrees[k] for k, v in form if v is None] == [a], r)
            indices.extend(v for _, v in form if v is not None)
        degrees.insert(0, sum(pair))
    check([degrees[k] for k, _ in forms[1]] == sorted(degrees), r)
    indices.extend(v for _, v in forms[1])
    check(indices == list(range(len(move))), "weight wrap", r)
    inverse = [json.loads(literal(text, 'b'+str(j))) for j in range(n)]
    check(all(len(row) == n for row in inverse), r)
    saved = [interval_row(text, 'j'+str(j), n) for j in range(n)]
    return forms, weights, move, inverse, saved, interval_row(text, 'fc', n)

def add(a, b):
    return (a[0]+b[0], a[1]+b[1])


def mul(a, b):
    p = [x*y for x in a for y in b]
    return (min(p)//S, -(max(p)//-S))


class Tape:
    """Each arc stores an interval for a two-point secant coefficient."""

    def __init__(self):
        self.val = []
        self.arcs = []

    def put(self, value, parents=()):
        i = len(self.val)
        self.val.append(value)
        self.arcs.append(parents)
        return i

    def times(self, x, y):
        # Δ(xy) = y₁ Δx + x₂ Δy
        a, b = self.val[x], self.val[y]
        return self.put(mul(a, b), ((x, b), (y, a)))

    def total(self, args):
        args = list(args)
        low = sum(self.val[j][0] for j in args)
        high = sum(self.val[j][1] for j in args)
        return self.put((low, high), [(j, ONE) for j in args])

    def pull(self, i, slots):
        cotangent = [ZERO]*len(self.val)
        cotangent[i] = ONE
        for j in range(i, -1, -1):
            c = cotangent[j]
            if c == ZERO:
                continue
            for k, factor in self.arcs[j]:
                cotangent[k] = add(cotangent[k], mul(c, factor))
        return [cotangent[j] for j in slots]


def circuit(forms, weights, move, radius):
    trace = Tape()
    params = []
    slots = {}
    for i, c in zip(move, weights, strict=True):
        rad = 0 if i is None else radius
        params.append(trace.put((c-rad, c+rad)))
        if i is not None:
            slots[i] = params[-1]
    z, e = trace.put(ZERO), trace.put(ONE)
    memory = [[z, e], [e]]

    def linear(form):
        top = max(len(memory[k]) for k, _ in form)
        return [trace.total(memory[k][j] if p is None else trace.times(memory[k][j], params[p])
                            for k, p in form if j < len(memory[k])) for j in range(top)]

    for l, h in forms[0]:
        a, b = linear(l), linear(h)
        v = [trace.total(trace.times(a[j], b[k-j]) for j in range(len(a)) if 0 <= k-j < len(b))
             for k in range(len(a)+len(b)-1)]
        memory.insert(0, v)
    out = linear(forms[1])
    inputs = [slots[k] for k in range(len(slots))]
    check(len(out) == len(inputs), "output length")
    return [trace.val[j] for j in out], [trace.pull(j, inputs) for j in out]


def worst(a):
    return max(abs(a[0]), abs(a[1]))


def dot(row, values):
    intervals = [mul((x, x), y) for x, y in zip(row, values, strict=True)]
    return (sum(t[0] for t in intervals), sum(t[1] for t in intervals))


def error(inverse, secants):
    rows = []
    for i, r in enumerate(inverse):
        total = 0
        for j, column in enumerate(zip(*secants, strict=True)):
            c = dot(r, column)
            total += worst(add(c, (-S*int(i == j),)*2))
        rows.append(total)
    return max(rows)


def verify(record):
    m, degree = record[:2]
    text = (ROOT / f'D{degree}.lean').read_text(encoding='utf-8')
    forms, weights, move, inverse, saved, expected = parse(text, record)
    center, _ = circuit(forms, weights, move, 0)
    check(center == expected, "residual", degree)
    residual = center[:-1] + [add(center[-1], (-S, -S))]
    _, fresh = circuit(forms, weights, move, RADIUS)
    norm = max(sum(map(abs, r)) for r in inverse)
    step = max(worst(dot(row, residual)) for row in inverse)
    saved_loss = error(inverse, saved)
    new_loss = error(inverse, fresh)
    check(norm <= 2**18*S and step <= 2**20, "center", degree)
    for loss in [saved_loss, new_loss]:
        check(loss <= S//4, "lipschitz", degree, loss)
        check(step*S + norm*ETA + loss*RADIUS < RADIUS*S, "self-map", degree)
    altered = [[0]*len(inverse)] + inverse[1:]
    check(error(altered, fresh) >= S, "singular preconditioner", degree)
    return [m, degree, norm, step, saved_loss, new_loss]


def main():
    data = (ROOT/'real67.json').read_bytes().replace(b'\r\n', b'\n')
    check(sha256(data).hexdigest() == DATA, 'unexpected input')
    rows = [verify(record) for record in json.loads(data) if record[0] in (5, 6)]
    expected = [(m, j) for m, start, end in [(5, 15, 18), (6, 21, 29)] for j in range(start, end)]
    check([tuple(a[:2]) for a in rows] == expected, 'degree coverage')
    for result in rows:
        print(*result)
    print('result sha256', sha256(json.dumps(rows, separators=(',', ':')).encode()).hexdigest())


if __name__ == '__main__':
    main()
