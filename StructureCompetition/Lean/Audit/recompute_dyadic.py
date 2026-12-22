"""Independent exact comparisons for CUBIC-MENUS §3.

Use Python 3.11+ in the repository. With --lean, first build
StructureCompetition.CubicArithmetic.RadicalSign in the adjacent Lean tree.
The reference signs use prime factorization and successive conjugates.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, lcm
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import json
import runpy
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
REF = ROOT.parent / 'cubic_menu.py'
EXPECTED = '76f53273386db2f8b4f7affd572f4f37ccb2360b1cd6a3366b6b69a3bf4e11ac'


def require(test, *context):
    if not test:
        raise ValueError(context)


@cache
def split_square(r):
    """Return k,d in sqrt(r) = k*sqrt(d), d squarefree."""
    if not r:
        return 0, 1
    k, d, p = 1, 1, 2
    while p*p <= r:
        while r % (p*p) == 0:
            r //= p*p
            k *= p
        if r % p == 0:
            r //= p
            d *= p
        p += 1
    return k, d*r


def collect(pairs):
    d = {}
    for c, r in pairs:
        if not c:
            continue
        k, s = split_square(r)
        d[s] = d.get(s, 0) + c*k
    return {r: c for r, c in d.items() if c}


def norm_difference(a, b, p):
    out = {}
    for sign, part in ((1, a), (-p, b)):
        for r, c in part.items():
            for s, d in part.items():
                k = gcd(r, s)
                t = (r//k) * (s//k)
                out[t] = out.get(t, 0) + sign * k * c * d
    return {d: c for d, c in out.items() if c}


def sign(values):
    """A + sqrt(p)*B. Opposite signs reduce to sign(A) sign(A²-pB²)."""
    if not values:
        return 0
    if len(values) == 1:
        return 1 if next(iter(values.values())) > 0 else -1
    sample = next(d for d in values if d > 1)
    p = next(j for j in range(2, sample+1) if sample % j == 0)
    a = {d: c for d, c in values.items() if d % p}
    b = {d//p: c for d, c in values.items() if not d % p}
    sa, sb = sign(a), sign(b)
    if not sa or not sb or sa == sb:
        return sa or sb
    return sa * sign(norm_difference(a, b, p))


def representatives(pairs):
    """First nonzero representative, retaining classes even under cancellation."""
    reps, coeff = {}, {}
    for c, r in pairs:
        if c and r:
            k, s = split_square(r)
            v = reps.setdefault(s, r)
            coeff[v] = coeff.get(v, 0) + c * Q(k, split_square(v)[0])
    return [(c, v) for v, c in coeff.items()]


def grid(group, expected):
    d = lcm(*(c.denominator for c, _ in group))
    whole = [(int(c*d), r) for c, r in group if c]
    require(all((c*d).denominator == 1 for c, _ in group), group)
    if not whole:
        require(not expected, group)
        return d, whole, 0
    require(expected, group)
    for bits in (16, 32, 64, 128, 256, 512, 1024, 2048):
        low = high = 0
        for c, r in whole:
            n = r * 4**bits
            f = isqrt(n)
            t = (c*f, c*(f+(f*f < n)))
            low += min(t)
            high += max(t)
        require(high-low <= sum(abs(c) for c, _ in whole), group)
        if low > 0 or high < 0:
            require((1 if low > 0 else -1) == expected, group)
            return d, whole, bits
    raise ArithmeticError('The finite test family exceeded its intended precision')


def cases():
    yield []
    for i, j in product(range(1, 49), repeat=2):
        yield [(Q(1, i), i*i*j), (Q(-1), j)]
        yield [(Q(-2, 3*i), i*i*j), (Q(2, 3), j), (Q(1, 11), 4*j), (Q(-1, 11), 4*i)]
    for row in product((-1, 0, 1), repeat=6):
        yield [(Q(c, i+1), d) for i, (c, d) in enumerate(zip(row, [1, 2, 3, 5, 6, 30], strict=True))]
    rng = Random(1729)
    for _ in range(500):
        data = [(Q(rng.randrange(-9, 10), rng.randrange(1, 25)),
                 rng.choice((1, 2, 3, 5, 6, 7, 14, 15, 21, 30, 35, 42, 70, 105, 210)) * rng.randrange(1, 9)**2)
                for _ in range(12)]
        yield data
        yield list(reversed(data))
    x, y = 1, 0
    for k in range(1, 251):
        x, y = x + 2*y, x + y
        if k in (1, 6, 13, 25, 50, 100, 160, 200, 250):
            require(x*x-2*y*y == (-1)**k, k)
            for s in (-1, 1):
                yield [(Q(s*x, 17), 1), (Q(-s*y, 17), 2)]


def input_line(data):
    return ' '.join(f'{c.numerator}/{c.denominator}/{r}' for c, r in data)


def output_line(data, result):
    group = representatives(data)
    d, whole, bits = grid(group, result)
    return f'{result}\t{input_line(group)}\t{d}\t{input_line(whole)}', bits


LEAN = r"""
module
public meta import StructureCompetition.CubicArithmetic.RadicalSign
public import StructureCompetition.CubicArithmetic.RadicalSign
@[expose] public section
open StructureCompetition.CubicArithmetic.DyadicTest

def parse (x : String) : Option Term := do
  let [s,t,u] := x.splitOn "/" | none
  let d ← t.toNat?
  guard (0 < d)
  return (((← s.toInt?) : ℚ) / d, ← u.toNat?)

def showRow (xs : List Term) :=
  String.intercalate " " (xs.map fun a => s!"{a.1.num}/{a.1.den}/{a.2}")

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let s ← stream.getLine
    if s.isEmpty then break
    let some l := ((s.trimAscii.toString.splitOn " ").filter (· != "")).mapM parse
      | throw (IO.userError "invalid input")
    let result := match radicalSign l with
      | .eq => "0"
      | .lt => "-1"
      | .gt => "1"
    let g := group l
    let h := (prepare l).map (fun a => ((a.1:ℚ),a.2))
    IO.println s!"{result}\t{showRow g}\t{denominator g}\t{showRow h}"
"""


def encoded(lines):
    return ('\n'.join(lines)+'\n').encode('ascii')


def run_lean(inputs, expected):
    with TemporaryDirectory() as path:
        src = Path(path)/'DirectSign.lean'
        src.write_text(LEAN, encoding='utf-8', newline='\n')
        cmd = ['lake', 'env', 'lean', '--trust=0', '-DwarningAsError=true', '--run', str(src)]
        proc = subprocess.run(cmd, cwd=ROOT, input=encoded(inputs), capture_output=True)
    require(not proc.returncode and not proc.stderr, proc.stderr[-900:], proc.stdout[:900])
    actual = proc.stdout.decode().splitlines()
    require(len(actual) == len(expected), len(actual), len(expected))
    for i, (x, y) in enumerate(zip(actual, expected, strict=True)):
        require(x == y, inputs[i], x, y)


def main():
    parser = ArgumentParser()
    parser.add_argument('--lean', action='store_true')
    opt = parser.parse_args()
    require(sha256(REF.read_bytes().replace(b'\r\n', b'\n')).hexdigest() == EXPECTED, REF)
    original = runpy.run_path(str(REF))['radical_sign']
    inputs, expected = [], []
    count, precision = Counter(), Counter()
    for data in cases():
        target = sign(collect(data))
        output, bits = output_line(data, target)
        observed = original(data)
        require(observed == target, data, target, observed)
        count[target] += 1
        precision[bits] += 1
        inputs.append(input_line(data))
        expected.append(output)
    if opt.lean:
        run_lean(inputs, expected)
    print(json.dumps(dict(rows=len(inputs), signs=count, precision=precision, lean=opt.lean,
                          input_sha256=sha256(encoded(inputs)).hexdigest(),
                          output_sha256=sha256(encoded(expected)).hexdigest()), sort_keys=True))


if __name__ == '__main__':
    main()
