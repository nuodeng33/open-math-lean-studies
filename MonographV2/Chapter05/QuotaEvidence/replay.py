"""Verify the quota construction with the exact parent projection it used."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import base64
import importlib.util
import zlib

HERE = Path(__file__).resolve().parent
CHAPTER = HERE.parent
QUOTA = CHAPTER / "RollingQuota"
PARENT = CHAPTER / "RemoteEvidence"
LIMITS = "8877e1852e37d8380fef5d75ae15ef79ceb0afc484ae255028ebd6625266b907"
BASE_PACKET = "f56d26bd652dea28b1743756a299707440eca16a1751e1236b02ad6955bb0643"
DRIVER = "e85d96ec994d638e8472009ad5d0b615378aeb332d83be5f5a3991e426c955d9"
RECEIPT = "c9719c6462a3d6b372eef9c909f5ec21494ee400c5c806d54088067327f07d0b"
PACKET = "80b7a4490fcc2a98c1e31c1a01bf2c8118cd7288a0172536dc6fe98745ff80aa"


def check(ok, label):
    if not ok:
        raise ValueError(label)


def load_driver():
    from hashlib import sha256
    driver = QUOTA / "jobs.py"
    check(sha256(driver.read_bytes()).hexdigest() == DRIVER, "incorrect quota driver")
    spec = importlib.util.spec_from_file_location("rolling_quota_driver", driver)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


jobs = load_driver()


def packet(raw, expected, receipt):
    check(jobs.sha(raw) == expected, "transport digest")
    decoder = zlib.decompressobj()
    body = decoder.decompress(base64.b64decode(raw, validate=True), 64 << 20)
    check(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail, "compression")
    d = jobs.parse(body)
    check(set(d) == {"receipt", "logs"}, "unexpected content")
    check(jobs.sha(jobs.encoded(d["receipt"])) == receipt, "uncompressed receipt")
    return d["receipt"], {k:v.encode() for k,v in d["logs"].items()}


def evidence():
    plan = jobs.inputs()
    jobs.layout(plan)
    jobs.references(plan, CHAPTER)
    parent = jobs.parse((PARENT / "Index.json").read_bytes())["limits"]
    check(parent["receipt"] == LIMITS and parent["packet"] == BASE_PACKET, "parent index")
    report, _ = packet((PARENT / "Receipts/limits.b64").read_bytes().strip(), BASE_PACKET, LIMITS)
    with TemporaryDirectory() as tmp:
        p = Path(tmp) / "limits.json"
        p.write_bytes(jobs.encoded(report))
        base, version = jobs.limits(plan, p, LIMITS)
    ident = jobs.identity(plan, LIMITS, base, version)
    rec, logs = packet((HERE / "quota.b64").read_bytes().strip(), PACKET, RECEIPT)
    check(len(base) == 626 and len(plan["order"]) == 22 and len(logs) == 45, "inventory")
    jobs.verify(plan, rec, logs, base, ident)
    check(len(rec["claims"]) == 6 and rec["replayed"][-1] == "QuotaRolling", "endpoints")
    return plan, rec, logs, base, ident


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--extract", type=Path)
    args = ap.parse_args()
    plan, rec, logs, _, _ = evidence()
    if args.extract:
        dst = args.extract
        dst.mkdir(parents=True, exist_ok=False)
        (dst / "verified.json").write_bytes(jobs.encoded(rec))
        (dst / "Inspect.lean").write_bytes(plan["probe"].encode())
        for name, raw in logs.items():
            (dst / name).write_bytes(raw)
    print("Verified quota extension", RECEIPT, flush=True)


if __name__ == "__main__":
    main()
