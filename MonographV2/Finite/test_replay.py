"""Small negative tests for the saved verification evidence."""
from __future__ import annotations

import argparse
import copy
import json
import lzma
from pathlib import Path
import replay as r


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("a malformed record was accepted")


def main(repo: Path):
    meta, _ = r.inspect(repo)
    case = meta["cases"][0]
    equations = json.loads(lzma.decompress((repo / r.BASES).read_bytes()))
    src = r.normalized(r.HERE / "Lean" / r.file_for(case["original_module"])).decode()
    out = r.normalized(r.HERE / "Lean" / r.file_for(case["endpoint_module"])).decode()
    case2 = copy.deepcopy(case)
    case2["variables"].reverse()
    reject(r.compare_equations, case2, equations, src, out)
    reject(r.compare_equations, case, equations, src.replace("0x", "0x1", 1), out)
    reject(r.compare_equations, case, equations, src, out.replace("Ideal.span", "Set.univ"))
    reject(r.decode, 1, 1, 31, 0)
    reject(r.decode, 31, 1, 31, 1)
    reject(r.decode, 1 + (1 << 64), 1, 31, 2)
    job = next(iter(meta["checks"]))
    values = meta["checks"][job]["objects"]
    log = r.normalized(r.HERE / "Evidence/Kernels" / (job + ".txt")).decode()
    reject(r.validate_kernel, log + log, values)
    reject(r.validate_kernel, "", values)
    job = next(iter(meta["audits"]))
    log = r.normalized(r.HERE / "Evidence/Audits" / (job + ".txt")).decode()
    counts = meta["audits"][job]["counts"]
    reject(r.validate_audit, log.replace("propext", "unexpected_axiom"), counts)
    reject(r.validate_audit, log.replace("DECL ", "OMITTED ", 1), counts)
    reject(r.decode, 1, 11, 31, 2, 64)
    bad = copy.deepcopy(case)
    bad["word_bits"] = 80 if bad["word_bits"] == 64 else 64
    reject(r.compare_equations, bad, equations, src, out)
    total = 12
    for row in meta["cases"]:
        if row["alias_module"]:
            source = r.normalized(r.HERE / "Lean" / r.file_for(row["original_module"])).decode()
            alias = r.normalized(r.HERE / "Lean" / r.file_for(row["alias_module"])).decode()
            reject(r.check_alias, row, source, alias.replace("TransferExtra.", ""))
            total += 1
    print(f"All {total} negative tests passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=r.HERE.parent.parent)
    main(parser.parse_args().repo.resolve())
