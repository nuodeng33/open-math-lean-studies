"""Check or compile an individual arithmetic certificate for Section 6.4.

Use a clean output directory for each case. An input inventory alone makes
no assertion about the success of Lean elaboration or kernel replay.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

import integer_rows
import replay

HERE = Path(__file__).resolve().parent
PLAN = HERE / "Evidence/RowInputs/sources.json"
PIN = "d590825a798d319be2109d3d6a5be54c75f49147ed90258167009ac05eaf48a1"
STRICT = ["-j1", "--trust=0", "-DwarningAsError=true",
          "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-R", "."]
BASE = ["JetWords.Place", "JetWords.Signed", "JetWords.Norm", "JetWords.Numeric",
        "JetWords.Slim.Core", "JetWords.Slim.Graph"]
CASES = tuple(range(2, 11))


def check(ok, why):
    if not ok:
        raise ValueError(str(why))


def digest(buf):
    return hashlib.sha256(buf).hexdigest()


def data(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


def inventory():
    buf = data(PLAN)
    check(digest(buf) == PIN, "input plan changed")
    spec = json.loads(buf)
    check(spec["lean"] == replay.LEAN and spec["mathlib"] == replay.MATHLIB, "pins")
    check(spec["flags"] == STRICT == replay.FLAGS, "strict options")
    check(set(spec["targets"]) == {f"{i:02}" for i in CASES}, "case inventory")
    return spec


def layout(n, plan):
    tag = f"{n:02}"
    prefix = "JetWords.Slim.V" + tag + "."
    chain = plan["targets"][tag]
    stages = 7 if n == 4 else 4
    want = [prefix + "Data", *[prefix + f"Checked{i:02}" for i in range(1, stages + 1)],
            prefix + "CheckedResult"]
    check(chain == want, "ordered stage names")
    files = {}
    stop = 0
    for mod in [*BASE, *chain]:
        buf = data(HERE / "Lean" / replay.file_for(mod))
        check(digest(buf) == plan["sources"][mod], mod + " source")
        txt = buf.decode("utf8")
        for parent in replay.IMPORT.findall(txt):
            if parent.startswith("JetWords."):
                check(parent in files, mod + " missing dependency " + parent)
            else:
                check(parent.split(".")[0] in {"Mathlib", "Lean"}, parent)
        files[mod] = buf
        if mod in chain[1:-1]:
            blocks = re.findall(r"^private theorem part(\d+) : block m xs sevenCubeOps "
                                r"(\d+) (\d+) (\w+) = s(\d+) := by$", txt, re.M)
            check(blocks and txt.count("  · decide +kernel") == len(blocks) * 2, mod + " tests")
            for name, start, length, src, end in blocks:
                check(int(start) == stop and src == ("start" if stop == 0 else f"s{stop}"),
                      mod + " gap")
                stop += int(length)
                check(name == end == str(stop) and int(length) > 0, mod + " end")
                check(f"theorem checked{stop} : before m xs sevenCubeOps {stop} = s{stop}" in txt,
                      mod + " omitted equality")
    check(stop == 2107, "final instruction")
    check("theorem passed : accepts m xs sevenCubeOps sevenCubeEnds d = true := by"
          in files[chain[-1]].decode("utf8"), "last theorem")
    integer_rows.read_case(n)
    return files


def inspection(tag, files, plan):
    template = data(HERE / "Evidence/Central/Inspect.lean")
    check(digest(template) == plan["inspection"], "inspection template")
    text = template.decode("utf8")
    lines = text[text.index("open Lean\n"):text.index("#print axioms")].splitlines()
    positions = [j for j, line in enumerate(lines) if line.startswith("    if #[") and
                 line.endswith("].contains m then")]
    check(len(positions) == 1, "inspection condition")
    lines[positions[0]] = "    if #[" + ", ".join(chr(96) + m for m in sorted(files)) + "].contains m then"
    prefix = f"JetWords.Slim.V{tag}."
    names = [prefix + "Checked.checked2107", prefix + "Checked.passed"]
    src = ["import Lean", "import " + prefix + "CheckedResult", "", *lines,
           *["#print axioms " + n for n in names]]
    return ("\n".join(src) + "\n").encode("utf8"), names


def run_one(argv, cwd, env):
    cmd = [os.fspath(a) for a in argv]
    t0 = time.monotonic()
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = p.stdout.replace(b"\r\n", b"\n")
    elapsed = round(time.monotonic() - t0, 3)
    check(p.returncode == 0, (cmd[-1], p.returncode, log[-1900:].decode("utf8", "replace")))
    check(not re.search(rb"\b(?:PANIC|sorryAx|Lean\.ofReduce\w+|error:|warning:)", log),
          (cmd[-1], log[-1400:]))
    return log, elapsed


def build(number, out, packages, bindir, plan):
    tag = f"{number:02}"
    files = layout(number, plan)
    probe, names = inspection(tag, files, plan)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_SYSROOT"] = str(bindir.parent)
    env.pop("LEAN_PATH", None)
    out.mkdir(parents=True, exist_ok=False)
    libs = [out]
    for k, rev in plan["dependencies"].items():
        repo = packages / k
        head, _ = run_one(["git", "rev-parse", "HEAD"], repo, env)
        dirty, _ = run_one(["git", "status", "--porcelain", "-uno"], repo, env)
        check(head.decode().strip() == rev and not dirty.strip(), "package " + k)
        lib = repo / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
    lean, checker = bindir / "lean", bindir / "leanchecker"
    version = run_one([lean, "--version"], out, env)[0].decode().strip()
    check(replay.LEAN in version, "Lean version")
    started = time.monotonic()
    entries = {}
    for m, buf in files.items():
        f = replay.file_for(m)
        (out / f).parent.mkdir(exist_ok=True, parents=True)
        (out / f).write_bytes(buf)
        obj = f.with_suffix(".olean")
        log, seconds = run_one([lean, *STRICT, "-o", obj, f], out, env)
        (out / (m + ".strict.log")).write_bytes(log)
        check(digest((out / f).read_bytes()) == plan["sources"][m], "changed source")
        entries[m] = {"source": digest(buf), "object": digest((out / obj).read_bytes()),
                      "log": digest(log), "seconds": seconds}
        print(f"Compiled {m} in {seconds}s", flush=True)
    (out / "Inspect.lean").write_bytes(probe)
    raw, spent = run_one([lean, *STRICT, "Inspect.lean"], out, env)
    (out / "Inspect.log").write_bytes(raw)
    table, axioms = replay.validate_audit(raw.decode(), files)
    check(names == list(axioms), "selected claims missing")
    log, elapsed = run_one([checker, "-v", "JetWords"], out, env)
    (out / "Kernel.log").write_bytes(log)
    actual = re.findall(r"^replaying (\S+)$", log.decode(), re.M)
    check(sorted(actual) == sorted(files), "kernel coverage")
    for m, entry in entries.items():
        src = out / replay.file_for(m)
        check(digest(src.with_suffix(".olean").read_bytes()) == entry["object"], m + " object after replay")
        check(digest(src.read_bytes()) == entry["source"], m + " source after replay")
    report = {"case": tag, "plan": PIN, "lean": version, "objects": entries, "modules": table,
              "endpoints": axioms, "inspection": digest(probe), "inspection_log": digest(raw),
              "inspection_seconds": spent, "replayed": actual, "kernel_log": digest(log),
              "kernel_seconds": elapsed, "seconds": round(time.monotonic() - started, 3)}
    final = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode("utf8")
    (out / "verified.json").write_bytes(final)
    print(f"Case {tag} verified in {report['seconds']}s. Receipt SHA256 {digest(final)}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--case", type=int, choices=CASES)
    cli.add_argument("--output", type=Path, help="run Lean in this new directory")
    cli.add_argument("--packages", type=Path, default=replay.LOCK / ".lake/packages")
    cli.add_argument("--bin", type=Path, help="Lean installation bin directory")
    opts = cli.parse_args()
    plan = inventory()
    integer_rows.read_graph()
    if opts.output:
        if not opts.case or not opts.bin:
            cli.error("supply --case and --bin for a build")
        build(opts.case, opts.output.resolve(), opts.packages.resolve(), opts.bin.resolve(), plan)
    else:
        for i in ([opts.case] if opts.case else CASES):
            files = layout(i, plan)
            inspection(f"{i:02}", files, plan)
            print(f"Case {i:02} source checked. No Lean invocation.")


if __name__ == "__main__":
    main()
