"""Verify the pinned legacy sources and rebuild the generic degree-32 tests."""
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
    "MatrixCertificates/Degree32BBranchArithmetic.lean": "be1683758da0901451401d53e81c6cee23dfee85",
    "MatrixCertificates/Degree32BGeneric.lean": "19cb2c78e9445f94538c8783ab896e33a1d55421",
    "MatrixCertificates/Degree32BLinear.lean": "da44b98cf9b6157341e695961ac84eb4d235187f",
    "MatrixCertificates/Degree32BLinear/Circuit.lean": "e68d6fc7f9e3f279e60ce6c3391304050ca0b2bf",
    "MatrixCertificates/Degree32BLinear/Density.lean": "a944b8455604998ba2db4e8f4aceef4d5f2d1544",
    "MatrixCertificates/Degree32BLinear/Guard.lean": "2758c375462d1a063b4f83679e4e98ed4f428848",
    "MatrixCertificates/Degree32BLinear/Pivots.lean": "8b4185274746f53d56582da5e339ebe5979679ff",
    "MatrixCertificates/Degree32BLinear/Recovery.lean": "cbc34a87b1f40d66b36a460a97110585631fe85e",
    "MatrixCertificates/Degree32BLinear/Regular.lean": "3331e1dc1e829df838f6c2c627de5b9d636290d6",
    "MatrixCertificates/Degree32BLinear/RowChanges.lean": "03232b5509b2a85e3faecd72ebeeeb7f97163f85",
    "MatrixCertificates/Degree32BranchCoordinate.lean": "7958a4b99ac24618b209114ab4407d22d8ecc906",
    "MatrixCertificates/Degree32TwoBranches.lean": "0bf8d2ec60b97549b4cd50590420ce8fae291699",
    "MatrixCertificates/FivefoldBallNoSOS.lean": "50357f6bc062710d9cd9aa349818b2e47b39056a",
    "MatrixCertificates/FivefoldBallWitness.lean": "dc9ecb0a7427802b65d20a86b2f05dcb0679c76b",
    "MatrixCertificates/MultiplicationFivefold.lean": "407688f2acecbfeca0e929fe55b91f7039a50f79",
    "MatrixCertificates/MultiplicationFivefoldOcticGuard.lean": "f49728c491c2099bba686905113951d0c7e8a257",
    "MatrixCertificates/MultiplicationFivefoldSOS.lean": "d64c35205b294177f426046539bd278cb8abdc44",
    "MatrixCertificates/MultiplicationFivefoldSlice.lean": "fb5ec76cb8c88e1d6ba0d71d9d10e42e022030a8",
    "MatrixCertificates/MultiplicationGenericExact.lean": "638f21b6291a9f6fe158570b21272ef8cfc29834",
    "MatrixCertificates/MultiplicationOddFiber.lean": "cea7ac4286bcbacf5adc47c16ab781c93e10a8be",
    "MatrixCertificates/MultiplicationRealFactorDescent.lean": "43a48cb3622b1d876cb2127a6d5d36d433bf5cc2",
    "MatrixCertificates/MultiplicationSwapParity.lean": "4e6d2fe6412b0f4db0fc65329f69b3da00480670",
    "MatrixCertificates/MultiplicationWireTranslation.lean": "1ac9c2ab8435edc419630aeb3782d87ff753d4f6"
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
