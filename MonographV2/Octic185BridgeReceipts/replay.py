"""Validate the bridge and its parent in the original variable order."""
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SOURCE = HERE.parent / "Octic185Bridge"
sys.path.insert(0, str(SOURCE))
import join

INDEX = "0dc99bdc64ffb4c1a5e0bef4ea45c2e79570fc651ad1618a3161f3b0e4fdf6a9"


def read_index(raw):
    join.require(hashlib.sha256(raw).hexdigest() == INDEX, "index")
    return json.loads(raw)


def verify():
    info = read_index((HERE / "Index.json").read_bytes().replace(b"\r\n", b"\n"))
    d = join.inputs(ROOT)
    file = HERE / "Bridge.b64"
    parent = HERE.parent / "Octic185Receipts/Receipt.b64"
    join.require(join.filehash(parent) == info["parent_receipt"], "parent receipt")
    r, result = join.receive(file, info["sha256"], d)
    join.require(result == {k: info[k] for k in ("modules", "compiled", "declarations", "goals")},
                 "result")
    join.require(len(r["runs"]) == info["logs"] == 28 and info["bytes"] == file.stat().st_size,
                 "log or receipt size")
    return info


if __name__ == "__main__":
    verified = verify()
    print("Verified 185 affine bridge", verified["modules"], verified["goals"])
