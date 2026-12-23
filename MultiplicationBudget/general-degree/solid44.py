"""Replay integer certificates for physical quartic powers at seven products."""

import argparse
import ctypes as ct
import json
import os
import subprocess
import sys
import tempfile
import threading
import time
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from contextlib import ExitStack
from hashlib import sha256
from pathlib import Path

from flint import arb_mat, ctx, fmpz_mat

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "solid44.cpp"
GRID = 1 << 16
W = 1 << 96
SEED = 1 << 49
N = 36
FACES = [(2, 1), (2, -1), (1, 1), (0, 1), (0, -1)]


def compile_solid(dest, trap=False):
    flags = [
        "-std=c++17",
        "-shared",
        "-O3",
        "-Wall",
        "-Wextra",
        "-fno-threadsafe-statics",
        "-fno-exceptions",
        "-fno-rtti",
    ]
    if trap:
        flags += ["-fsanitize=undefined", "-fsanitize-trap=undefined", "-ftrapv"]
    if os.name != "nt":
        flags.append("-fPIC")
    subprocess.run(
        [os.environ.get("QFACE_CXX", "clang"), *flags, str(SOURCE), "-o", str(dest)],
        cwd=dest.parent,
        check=True,
    )


def pack(vals):
    data = b"".join(int(v).to_bytes(16, "little", signed=True) for v in vals)
    buf = ct.create_string_buffer(len(data) + 15)
    out = (ct.c_char * len(data)).from_buffer(buf, (-ct.addressof(buf)) % 16)
    out.raw = data
    return out


def unpack(buf, n):
    b = buf.raw
    return [
        int.from_bytes(b[j : j + 16], "little", signed=True)
        for j in range(0, 16 * n, 16)
    ]


def inputs(row):
    face, i, j, h, scale, *v = row
    assert len(v) == 37 and v[5] == 0
    assert 0 <= face < 5 and 0 < scale < 256 and h > 0
    f, sign = FACES[face]
    co = []
    axis = 0
    for k in range(3):
        adj = (W // (16 ** (k + 2))) * scale ** (k + 2)
        if k == f:
            co.extend([adj * sign, 0, 0])
            continue
        lo = (i, j)[axis]
        u = adj // (2 * GRID)
        co.extend(
            [(2 * lo + h) * u, h * u if axis == 0 else 0, h * u if axis == 1 else 0]
        )
        axis += 1
    return [a * (W // SEED) for a in v], co


class Check:
    def __init__(self, path):
        self.lib = ct.CDLL(str(path.resolve()))
        self.lib.linearize.argtypes = [ct.c_void_p] * 3
        self.lib.verify.argtypes = [ct.c_void_p] * 4
        self.lib.linearize.restype = self.lib.verify.restype = ct.c_int

    def run(self, row):
        ctx.prec = 220
        xx, p = inputs(row)
        pv = pack(p)
        result = pack([0] * (N * N + N))
        for i in range(2):
            x = pack(xx)
            if self.lib.linearize(x, pv, result) != 1:
                return -20, []
            f = unpack(result, N * N + N)
            mat = fmpz_mat(N, N, f[: N * N])
            B = (arb_mat(mat).inv() * (W * W)).mid()
            vals = [a.floor().unique_fmpz() for a in B.entries()]
            if i == 0:
                step = fmpz_mat(N, N, vals) * fmpz_mat(N, 1, f[-N:])
                for t, w in enumerate(step.entries()):
                    xx[t + int(t >= 5)] -= int(w // W)
        code = self.lib.verify(x, pv, pack(vals), result)
        return code, unpack(result, 4) if code > 0 else []


def read(files):
    rows = []
    for path in files:
        for i, line in enumerate(path.read_bytes().splitlines(), 1):
            row = list(map(int, line.split()))
            if (
                len(row) != 42
                or not 0 <= row[0] < 5
                or row[10]
                or row[3] <= 0
                or not 0 < row[4] < 256
            ):
                raise ValueError(f"invalid input {path.name} line {i}")
            rows.append(row)
    if not rows:
        raise ValueError("empty input")
    return rows


def partition(rows, all_faces):
    groups = defaultdict(list)
    for face, i, j, h, *_ in rows:
        groups[face].append((i, j, h))
    if all_faces and set(groups) != set(range(5)):
        raise ValueError("need the five faces")
    for face, cells in sorted(groups.items()):
        x0, y0 = [0 if k == 1 else -GRID for k in range(3) if k != FACES[face][0]]
        events = defaultdict(list)
        for num, (i, j, h) in enumerate(cells):
            assert x0 <= i <= GRID - h and y0 <= j <= GRID - h and h > 0
            events[i].append((num, j, j + h))
            events[i + h].append((num, 0, 0))
        boundaries = sorted(events)
        assert boundaries[0] == x0 and boundaries[-1] == GRID
        active = {}
        for edge in boundaries:
            for num, a, b in events[edge]:
                if a == b:
                    del active[num]
                else:
                    active[num] = (a, b)
            if edge == GRID:
                assert not active
                continue
            last = y0
            for lo, hi in sorted(active.values()):
                assert last == lo, (face, edge, last, lo)
                last = hi
            assert last == GRID
        print("partition", face, "rows", len(cells), flush=True)


def initialize(path):
    global solver, pool
    solver = Check(path)
    threading.stack_size(64 << 20)
    pool = ThreadPoolExecutor(max_workers=1)


def work(job):
    idx, row = job
    start = time.perf_counter()
    try:
        code, details = pool.submit(solver.run, row).result()
    except (
        ArithmeticError,
        ValueError,
        TypeError,
        RuntimeError,
        ct.ArgumentError,
    ) as exc:
        code, details = -99, [str(exc)]
    return [idx, row[:5], code, details, round(time.perf_counter() - start, 6)]


def tag(rows, trap):
    h = sha256()
    for path in (Path(__file__), SOURCE):
        h.update(path.read_bytes())
    h.update(str(trap).encode())
    for row in rows:
        h.update(json.dumps(row, separators=(",", ":")).encode())
    return h.hexdigest()


def main():
    if not __debug__ or sys.byteorder != "little":
        raise RuntimeError("enable assertions and use a little-endian host")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("data", type=Path, nargs="+")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument(
        "--ids", nargs="+", type=int, help="zero-based subset for diagnostics only"
    )
    ap.add_argument("--all-faces", action="store_true", help="require all five faces")
    ap.add_argument("--trap", action="store_true")
    ap.add_argument("--log", type=Path, help="new JSON-lines log file")
    ap.add_argument(
        "--resume",
        action="store_true",
        help="trust previous successful rows in the same log",
    )
    ap.add_argument("--progress", type=int, default=25)
    args = ap.parse_args()
    if args.resume and not args.log:
        ap.error("--resume needs --log")
    if args.ids and args.all_faces:
        ap.error("--ids is for partial checks only")
    if args.jobs < 1 or args.progress < 1:
        ap.error("counts must be positive")
    rows = read(args.data)
    if args.ids:
        if any(i < 0 or i >= len(rows) for i in args.ids):
            ap.error("index out of bounds")
    else:
        partition(rows, args.all_faces)
    sel = list(dict.fromkeys(args.ids)) if args.ids else list(range(len(rows)))
    ident = tag(rows, args.trap)
    print(
        "sha256",
        ident,
        "rows",
        len(rows),
        "selected",
        len(sel),
        "trap",
        args.trap,
        flush=True,
    )
    passed = {}
    if args.resume:
        with args.log.open(encoding="ascii") as log:
            if json.loads(next(log)) != {"sha256": ident}:
                raise ValueError("stale log")
            for line in log:
                idx, key, code, details, _ = json.loads(line)
                if key != rows[idx][:5]:
                    raise ValueError("incorrect row")
                if code > 0:
                    passed[idx] = (code, details)
        print(
            "reusing",
            len(set(sel) & passed.keys()),
            "successful rows from trusted log",
            flush=True,
        )
    todo = [(i, rows[i]) for i in sel if i not in passed]
    errors = []
    start = time.perf_counter()
    if todo:
        with ExitStack() as stack:
            log = (
                stack.enter_context(
                    args.log.open("a" if args.resume else "x", encoding="ascii")
                )
                if args.log
                else None
            )
            if log and not args.resume:
                print(json.dumps({"sha256": ident}), file=log, flush=True)
            td = stack.enter_context(tempfile.TemporaryDirectory())
            lib = Path(td).resolve() / (
                "checker.dll" if os.name == "nt" else "checker.so"
            )
            compile_solid(lib, args.trap)
            workers = stack.enter_context(
                ProcessPoolExecutor(
                    max_workers=args.jobs, initializer=initialize, initargs=(lib,)
                )
            )
            for n, rec in enumerate(workers.map(work, todo, chunksize=1), 1):
                idx, key, code, details, elapsed = rec
                if log:
                    print(json.dumps(rec, separators=(",", ":")), file=log, flush=True)
                if code <= 0:
                    errors.append(idx)
                    print("failed", idx, "code", code, rows[idx], details, flush=True)
                else:
                    passed[idx] = (code, details)
                if args.ids:
                    print(
                        "row",
                        idx,
                        key,
                        "code",
                        code,
                        "margins",
                        details,
                        "seconds",
                        elapsed,
                        flush=True,
                    )
                if n % args.progress == 0 or n == len(todo):
                    print(
                        "processed",
                        n,
                        "of",
                        len(todo),
                        "failed",
                        len(errors),
                        "seconds",
                        round(time.perf_counter() - start, 2),
                        flush=True,
                    )
    if errors:
        print("failed indices", errors, flush=True)
        raise SystemExit(1)
    for face in sorted({rows[i][0] for i in sel}):
        ids = [i for i in sel if rows[i][0] == face]
        maxratio = max(passed[i][1][0] for i in ids)
        margins = [min(passed[i][1][j] for i in ids) for j in (1, 2, 3)]
        print(
            "face",
            face,
            "rows",
            len(ids),
            "steps",
            sorted(Counter(passed[i][0] for i in ids).items()),
            "max ratio * 1e9 rounded up",
            maxratio,
            "guard margins * 2^96",
            margins,
            flush=True,
        )
    print(
        "diagnostic rows" if args.ids else "closed face partitions",
        "passed",
        len(sel),
        flush=True,
    )


if __name__ == "__main__":
    main()
