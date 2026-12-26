"""Negative tests for the coefficient reconstruction and proof records."""
from __future__ import annotations

import argparse
from pathlib import Path

import derive_rows as d
import replay as r


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("invalid data accepted")


def main(repo):
    meta, _ = r.inspect(repo)
    source = r.normalized(r.HERE / "Lean/ShiftLabel/Rows.lean").decode()
    reject(d.verify, source.replace("def rawResidue7", "def rawResidue6"))
    reject(d.verify, source.replace(",16)", ",17)", 1))
    reject(d.divide, [d.ONE], [d.ZERO])
    reject(d.Jet({31: 1}).__mul__, d.Jet({1: 1}))
    reject(d.orders, d.Jet({d.variable(20): 1}))
    audit = meta["audits"]["ShiftRows"]
    text = r.normalized(r.HERE / "Evidence/Audits/ShiftRows.txt").decode()
    reject(r.validate_audit, text.replace("propext", "unexpected"), audit["counts"])
    reject(r.validate_audit, text.replace("DECL ", "OMITTED ", 1), audit["counts"])
    check = meta["checks"]["Shift"]
    replay = r.normalized(r.HERE / "Evidence/Kernels/Shift.txt").decode()
    reject(r.validate_kernel, replay + replay, check["objects"])
    reject(r.validate_kernel, "", check["objects"])
    print("All 9 negative tests passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=r.HERE.parent.parent)
    main(parser.parse_args().repo.resolve())
