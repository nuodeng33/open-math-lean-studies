"""Replay all 335 frozen ordered-B inputs and check full reduced bases.

First generate the five input directories using the original scripts with
--emit. They must be named after the script stems. Run this checker in a
separate work directory, with Python 3.10+, Git for provenance, and msolve.
All intermediate inputs and complete solver outputs remain outside the source.
"""

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

GROUPS = {
    "reflection_free_ninth":
        (50, "e6dd5958404cb46917433167108c19f9be662cf13dcf18b8d75942049c42dd2d"),
    "reflection_free_tenth_g":
        (26, "5b41b01b006ef7104b651842af94096f602a01346c6c2b05b35099eec36da180"),
    "reflection_tenth_complete":
        (142, "c34265494a198cb882ff3bf7127fb78aee3d2504a04f905f8c6fa6376cd1db6f"),
    "reflection_balanced_complete":
        (101, "9e5850a21ac504c6687c3d1d97f66ce14c8d27a7bc761c4b71ad216b3e453e81"),
    "reflection_octic_rank":
        (16, "91df9fc2eed36f55f1472d16d830daeb4c5d6670a098bde06bb9fe25a09e99ca"),
}


def require(value, text):
    if not value:
        raise ValueError(text)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs(path):
    for group, (count, expected) in GROUPS.items():
        files = sorted((path/group).glob("*.in"), key=lambda p: p.stem)
        require(len(files) == count, group + " count")
        digest = hashlib.sha256()
        for f in files:
            digest.update(f.stem.encode() + b"\0" + f.read_bytes())
        require(digest.hexdigest() == expected, group + " digest")
        print(group, count, digest.hexdigest(), flush=True)
        yield from files


def requirements(f):
    g = f.parent.name
    if g == "reflection_tenth_complete" and f.stem == "affine":
        return "bwgr", 3, 16
    if g == "reflection_balanced_complete" and f.stem == "main":
        return "", 4, 16
    if g == "reflection_octic_rank":
        return ("afsnm" if "sq" in f.stem else ""), 1, 14
    return "", 1, 15


def inspect(f, result):
    """Check the polynomials themselves, including direction relations."""
    names, modulus = f.read_text().splitlines()[:2]
    data = result.read_text()
    require("#Reduced Groebner basis data" in data, f"{f}: missing full basis")
    require(re.search(r"#field characteristic:\s+" + modulus + r"$", data, re.M), f"{f}: modulus")
    order = re.search(r"#variable order:\s+(.+)$", data, re.M)
    require(order and order[1].replace(" ", "") == names, f"{f}: variable order")
    require("graded reverse lexicographical" in data, f"{f}: monomial order")
    body = "".join(x for x in data.splitlines() if not x.startswith("#")).replace(" ", "")
    require(body.startswith("[") and body.endswith("]:"), f"{f}: output format")
    polys = body[1:-2].split(",")
    count = int(re.search(r"#length of basis:\s+(\d+)", data)[1])
    require(len(polys) == len(set(polys)) == count, f"{f}: basis length")
    required, _, _ = requirements(f)
    if required:
        require({f"1*{v}^1" for v in required} <= set(polys), f"{f}: pure direction equations")
    else:
        require(polys == ["1"], f"{f}: expected unit ideal")
    return sorted(polys)


def solve(f, mode, out, exe, env, lock, check_only):
    required, threads, table = requirements(f)
    dest = out/f.parent.name
    dest.mkdir(exist_ok=True, parents=True)
    job = dest/(f.stem + "." + str(mode))
    output = Path(str(job) + ".out")
    receipt = Path(str(job) + ".json")
    options = ["-t", str(threads), "-s", str(table), "-l", str(mode), "-v", "0", "-g", "2"]
    stamp = {"binary": sha(exe), "input": sha(f), "options": options}
    if receipt.exists():
        stored = json.loads(receipt.read_bytes())
        require(all(stored[k] == v for k, v in stamp.items()), f"{job}: invalid receipt")
        require(stored["output"] == sha(output), f"{job}: stale output")
        return inspect(f, output)
    require(not check_only, f"{job}: no receipt")
    temp = Path(str(job) + f".{time.monotonic_ns()}.partial")
    cmd = [str(exe), *options, "-f", str(f), "-o", str(temp)]
    if lock and threads > 1:
        cmd = ["flock", str(lock), *cmd]
    started = time.monotonic()
    if threads > 1:
        print("Starting", f.parent.name, f.stem, mode, flush=True)
    log = subprocess.run(cmd, env=env, capture_output=True, check=True)
    require(not log.stderr and not log.stdout, f"{job}: unexpected diagnostic {log}")
    data = inspect(f, temp)
    temp.replace(output)
    stamp.update(output=sha(output), size=len(data), required=required or "1",
                 elapsed_seconds=round(time.monotonic()-started, 3))
    receipt.write_text(json.dumps(stamp, sort_keys=True, indent=2)+"\n")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--msolve", type=Path, required=True)
    parser.add_argument("--solver-lib", type=Path)
    parser.add_argument("--heavy-lock", type=Path)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    exe = args.msolve.resolve(strict=True)
    env = dict(os.environ, OMP_NUM_THREADS="4", OMP_THREAD_LIMIT="4")
    if args.solver_lib:
        env["LD_LIBRARY_PATH"] = str(args.solver_lib.resolve(strict=True))
    paths = list(inputs(args.inputs.resolve(strict=True)))
    paths.sort(key=lambda f: requirements(f)[1])
    totals = Counter()
    rows = []
    for i, f in enumerate(paths, 1):
        a, b = [solve(f, mode, args.work, exe, env, args.heavy_lock, args.check_only)
                for mode in (1, 2)]
        require(a == b, f"{f}: full bases differ across exact modes")
        required, threads, _ = requirements(f)
        totals[required or "1"] += 1
        rows.append([f.parent.name, f.stem, sha(f), required or "1", len(a),
                     hashlib.sha256("\n".join(a).encode()).hexdigest()])
        if required or threads > 1 or i % 25 == 0:
            print(i, f.parent.name, f.stem, "bases agree", len(a), flush=True)
    require(totals == {"1": 328, "bwgr": 1, "afsnm": 6}, str(totals))
    report = json.dumps(sorted(rows), separators=(",", ":")).encode()
    record = args.work/"results.json"
    if args.check_only:
        require(record.read_bytes() == report, "summary mismatch")
    else:
        record.write_bytes(report)
    print("verified", len(rows), "systems", dict(totals), sha(record))


if __name__ == "__main__":
    main()
