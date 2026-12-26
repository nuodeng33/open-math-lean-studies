"""Negative tests for the Chapter 3 proof record verifier."""
from __future__ import annotations

import argparse
from pathlib import Path
import replay as r


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("invalid evidence accepted")


def main(repo):
    meta, _ = r.inspect(repo)
    reject(r.file_for, "Bad/Module")
    m = next(iter(meta["modules"]))
    info = dict(meta["modules"][m])
    reject(r.source, repo, m, dict(info, source="0"*64))
    reject(r.source, repo, m, dict(info, compiled_source="0"*64))
    reject(r.source, repo, m, dict(info, root=".."))
    old = next(k for k, x in meta["reused"].items() if x["kind"] == "shift")
    reject(r.verify_history, repo, meta["modules"][old], old, dict(meta["reused"][old], receipt="0"*64))
    old = next(k for k, x in meta["reused"].items() if x["kind"] == "prior")
    reject(r.verify_history, repo, meta["modules"][old], old, dict(meta["reused"][old], log="0"*64))
    audit = meta["audits"]["SecondFirst"]
    text = r.normalized(r.HERE / "Evidence/Audits/SecondFirst.txt").decode()
    reject(r.validate_audit, text.replace("propext", "other"), audit["counts"])
    reject(r.validate_audit, text.replace("DECL ", "OMITTED ", 1), audit["counts"])
    check = meta["checks"]["SecondFirst"]
    out = r.normalized(r.HERE / "Evidence/Kernels/SecondFirst.txt").decode()
    reject(r.validate_kernel, out + out, check["objects"])
    reject(r.validate_kernel, "", check["objects"])
    print("All 10 negative tests passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=r.HERE.parent.parent)
    main(parser.parse_args().repo.resolve())
