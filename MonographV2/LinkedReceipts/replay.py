"""Bind each original-equation obstruction to its previously verified proof objects."""
from pathlib import Path
from copy import deepcopy
import argparse
import hashlib
import sys

ROOT = Path(__file__).resolve().parent
BOOK = ROOT.parent
VERIFIER = BOOK / "LinkedEnds" / "jobs.py"
if hashlib.sha256(VERIFIER.read_bytes().replace(b"\r\n", b"\n")).hexdigest() != "81d3512a4b0e74dca80c8f0a1bbfff398c9d8e01b6163533e9a685bf523c213a":
    raise ValueError("linked verifier digest")
sys.path.insert(0, str(VERIFIER.parent))
import jobs as j
j.require(Path(j.__file__).resolve() == VERIFIER, "linked verifier path")

PINS = {
    "177": {
        "packet": "6133c45d0be7a40da713615b5baa25f3d093bea47364a99b5a5bf98359739902",
        "receipt": "b65bd230685ea45c94b5bff85644c88e8e58483ceadb886ee9a5d0cfe4a02d0c",
        "inventory": "ec74024602b4222a41bc2169cfbb8ec3535e1a6b70e8d6292cc1a17a79e12375",
        "inventory_content": "0ad7a5ed380ed20988483cc9005c90b7d25d06369c3da520d0217da52a11bee8",
        "parent": "801afbc5332bf02f18efc4dcd24499bdaa465240479b328e85585cbbb76ee896"
    }
}


def reject(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise ValueError("accepted a changed input")


def check_case(tag, altered):
    pins = PINS[tag]
    inputs = j.source_input(BOOK.parent, tag)
    rec, summary = j.accepted_parent(inputs, BOOK / "SplitReceipts", pins["parent"])
    packet = j.read_file(ROOT / "Evidence" / (tag + ".b64"))
    inv = j.read_file(ROOT / "Evidence" / (tag + "-companions.b64"))
    j.require(j.digest(inv) == pins["inventory"], "companion packet")
    artifacts = j.unpack(inv)
    j.require(j.digest(j.encoded(artifacts)) == pins["inventory_content"], "inventory digest")
    result = j.receive(inputs, rec, summary, packet, pins["packet"], pins["receipt"], inv)
    if altered:
        report = j.unpack(packet)
        target = inputs[5]["order"][-1]
        def damaged(edit):
            copy = deepcopy(report)
            edit(copy)
            reject(j.verify, inputs, rec, summary, copy, artifacts)
        damaged(lambda d: d["objects"].pop(target))
        damaged(lambda d: d["objects"][target]["imports"].clear())
        damaged(lambda d: d["objects"][target]["files_after"].update({".olean": "0"*64}))
        damaged(lambda d: d["logs"].pop(target + ".kernel.log"))
        damaged(lambda d: d["logs"][target + ".strict.log"].update(exit=1))
        damaged(lambda d: d["inspection"]["counts"].pop(target))
        damaged(lambda d: d["before"].update(inventory_sha="0"*64))
        damaged(lambda d: d["after"].update(inventory_sha="0"*64))
        def remove_use(d):
            audit = d["logs"]["Inspect.log"]
            audit["text"] = "".join(s for s in audit["text"].splitlines(True)
                                    if not s.startswith("USES "))
            audit["sha256"] = j.digest(audit["text"].encode())
        damaged(remove_use)
        partial = deepcopy(artifacts)
        partial.pop(next(iter(partial)))
        reject(j.verify, inputs, rec, summary, report, partial)
        reject(j.receive, inputs, rec, summary, packet, "0"*64, pins["receipt"], inv)
        reject(j.receive, inputs, rec, summary, packet, pins["packet"], "0"*64, inv)
        print("Rejected 12 changed inputs for", tag)
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--test", action="store_true")
    args = ap.parse_args()
    index = j.parse(j.read_file(ROOT / "Index.json"))
    j.require(set(index) == set(PINS), "linked case coverage")
    for tag in PINS:
        result = check_case(tag, args.test)
        j.require(j.same(index[tag], result), "linked claim record")
        print("VERIFIED", tag, result["theorem"], result["prior"], "parent modules,",
              result["new"], "new modules,", result["declarations"], "new declarations")


if __name__ == "__main__":
    main()
