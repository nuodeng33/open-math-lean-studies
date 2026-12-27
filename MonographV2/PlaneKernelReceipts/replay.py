"""Verify the saved stock replay of the actual-plane argument from the repository."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "PlaneKernel"))
import plane_replay as kernel
from check import canon

PIN = "e3d38ba3a3853335a57de089250a311937a10c9155e58f9f8bf66a12ff2128b8"
need = kernel.require
sha = kernel.ch.digest


def read():
    return tuple((HERE / name).read_bytes() for name in ("Index.json", "Accepted.json", "Receipt.b64"))


def verify(data, index, result, raw):
    need(sha(index) == PIN, "record provenance")
    pins = json.loads(index)
    need(pins["source"] == kernel.REV and pins["fingerprint"] == kernel.PIN, "strict graph")
    need(pins["receipt"] == sha(raw) and pins["summary"] == sha(result), "replay digests")
    summary = kernel.verify(data, kernel.stock.unpack(raw))
    summary.update(sha256=sha(raw), bytes=len(raw))
    need(canon(summary) == result, "summary mismatch")
    return summary


if __name__ == "__main__":
    outcome = verify(kernel.planes.inputs(), *read())
    print("Verified", outcome["modules"], "plane modules in", outcome["batches"], "batches")
    print(*outcome["conclusions"], sep="\n")
