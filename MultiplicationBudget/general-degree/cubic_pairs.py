"""All two-coordinate cubic perturbations at each of two budgets.

Use Python with assertions enabled. Both certification methods check
the complete intervals. The inputs are integer Newton proposals only.
"""

import ctypes as ct
from argparse import ArgumentParser
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from pathlib import Path

from nil_grades import examine
from nil_grades_check import compiled, estimate


def cells(n):
    table = defaultdict(list)
    source = Path(__file__).with_name(f"cubic-pairs{n}.txt")
    for line in source.read_text(encoding="ascii").splitlines():
        a, b, z, t, h, *u = map(int, line.split())
        assert n - 7 == len(u) and u[5] == 0 and max(map(abs, u)) <= 2**65
        table[(a, b), z].append(((a, b), z, [t], h, u))
    expected = set()
    for b, a in combinations(range(3, n - 5, 4), 2):
        for z in (a, -a, b, -b):
            expected.add(((a, b), z))
    assert set(table) == expected
    out = []
    for key in sorted(table):
        first = -(2**18)
        for r in sorted(table[key], key=lambda v: v[2]):
            assert r[2] == [first] and r[3] > 0
            first += r[3]
            out.append(r)
        assert first == 2**18
    print(
        n,
        "pairs",
        len(table) // 4,
        "faces",
        len(table),
        "closed intervals",
        len(out),
        flush=True,
    )
    return out


def second(n, data, trap):
    peak = 0
    with compiled(f"quartic_power{n}.cpp", trap, nil=True) as lib:
        lib.proposal_jac.argtypes = [ct.c_void_p] * 3
        lib.certify.argtypes = [ct.c_void_p] * 4
        for r in data:
            code, ret = estimate(lib, r)
            if code <= 0 or not (0 <= ret[0] < 10**9 and min(ret[1:]) > 0):
                raise ValueError((r[:4], code, ret))
            peak = max(peak, ret[0])
    print(n, "fixed point maximum ratio per billion", peak, "trap", trap, flush=True)


def main():
    parser = ArgumentParser()
    parser.add_argument("degree", type=int, choices=(32, 44))
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--trap", action="store_true")
    parser.add_argument("--only", choices=("arbitrary", "fixed"))
    arg = parser.parse_args()
    n = arg.degree
    data = cells(n)
    if arg.only != "arbitrary":
        second(n, data, arg.trap)
    if arg.only != "fixed":
        with ProcessPoolExecutor(arg.jobs) as pool:
            results = list(pool.map(examine, data, chunksize=3))
        print(
            n,
            "arbitrary precision maximum steps",
            max(k for k, m in results),
            "maximum ratio per 100 million",
            max(m for k, m in results),
            flush=True,
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
