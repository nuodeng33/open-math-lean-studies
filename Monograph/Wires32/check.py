"""Verify the pinned legacy sources and rebuild the additional degree-32 tests."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import hashlib
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT))
import verify_package as pkg
from verify_package import base

LEGACY = {
    "MatrixCertificates/Degree32FiveCoefficients.lean": "32a2ace64218f82ef65b5ca93d2a6e9f14273edb",
    "MatrixCertificates/MultiplicationFieldExchange.lean": "831dcdd06554d67eafc2ce13e26c93b6f48c1d93",
    "MatrixCertificates/Product24TwinBridge.lean": "dc10bc1a8d44b37895ae6fee679871d7ddd8001a",
    "MatrixCertificates/Product24TwinConjugate.lean": "05945e2d5c2798bc9ef1bb09d95cc284386e47e8",
    "MatrixCertificates/Product24TwinModel.lean": "b48241eece501aca7260803b820953a3fae668b0",
    "MatrixCertificates/Product24TwinNeighborhood.lean": "b9222f2467f1ea5df315fde9f06c1853283bcea4",
    "MatrixCertificates/Product24TwinOpen.lean": "4196c5d2b10d3209e98d5e70e66386ec9cec1422",
    "MatrixCertificates/Product24TwinScale.lean": "5274e9e0d6b3aa93b9413929db24aef2e00635d5",
    "MatrixCertificates/Product24TwinSplit.lean": "670426c0fe0e7d397a3e65248f2f0a26f3605796",
    "MatrixCertificates/Product24Twins.lean": "bc9df06b3dc3f7405f2beb65ae25de8fb4aa945a"
}


def original_sources(root):
    expected = {Path(name).name for name in LEGACY}
    actual = {p.name for p in HERE.glob("*.lean") if p.name != "Audit.lean"}
    base.require(len(expected) == len(LEGACY) and actual == expected, "legacy port coverage")
    for path, digest in LEGACY.items():
        data = base.read(root / path)
        blob = b"blob " + str(len(data)).encode() + b"\0" + data
        base.require(hashlib.sha1(blob).hexdigest() == digest, f"snapshot mismatch: {path}")


def check(work, build, originals):
    initial = {p: base.source_hash(p) for p in (Path(__file__), Path(pkg.__file__))}
    original_sources(originals)
    docs, rows = pkg.verify(HERE, work, build)
    original_sources(originals)
    base.require(all(h == base.source_hash(p) for p, h in initial.items()), "checker drift")
    report = json.loads(docs["AUDIT.json"])
    report.update(check_script_sha256=initial[Path(__file__)], original_blobs=LEGACY,
                  package_checker_sha256=initial[Path(pkg.__file__)])
    docs["AUDIT.json"] = json.dumps(report, sort_keys=True, indent=2, ensure_ascii=False) + "\n"
    return docs, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core-build", type=Path, required=True,
                        help="retained build verified by Legacy4371/verify.py")
    parser.add_argument("--build-dir", type=Path, help="new or empty folder for package objects")
    parser.add_argument("--originals", type=Path, default=ROOT.parent / "MatrixFormal")
    parser.add_argument("--record", action="store_true", help="update the verification snapshots")
    parser.add_argument("--report", type=Path, help="save all constant dependencies")
    parser.add_argument("--replay-lock", type=Path, help="acquire this flock per replay")
    args = parser.parse_args()
    if args.replay_lock:
        os.environ["MF25_REPLAY_LOCK"] = str(args.replay_lock.resolve())
    with tempfile.TemporaryDirectory(prefix=HERE.name + "-") as tmp:
        work = args.build_dir.resolve() if args.build_dir else Path(tmp).resolve()
        work.mkdir(exist_ok=True, parents=True)
        base.require(not any(work.iterdir()), "proof directory is not empty")
        docs, rows = check(work, args.core_build.resolve(strict=True), args.originals.resolve(strict=True))
    for name, data in docs.items():
        if args.record:
            (HERE / name).write_bytes(data.encode())
        else:
            base.require(base.read(HERE / name) == data.encode(), f"{name} mismatch")
    if args.report:
        args.report.write_text(json.dumps(rows, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
