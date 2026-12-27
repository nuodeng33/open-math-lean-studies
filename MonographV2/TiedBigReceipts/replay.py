"""Verify the combined evidence for the five unit ideals of the balanced chart."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
JOBS = HERE.parent / "TiedBigJobs"
INDEX = "bfccb11e21d0d7fa98bb3b2bba73c4133613e92d995ff22a41af626c97e81ccb"
sys.path.insert(0, str(JOBS))
import receipt as driver


def check(ok, message):
    if not ok:
        raise ValueError(message)


def read(index, raw):
    index = index.replace(b"\r\n", b"\n")
    check(sha256(index).hexdigest() == INDEX, "index bytes")
    info = json.loads(index)
    check(len(raw) == info["receipt_bytes"], "length")
    check(sha256(raw).hexdigest() == info["receipt_sha256"], "receipt digest")
    return info, driver.decode_packet(raw)


def summary(info, packet):
    check(packet["identity"] == info["identity"], "build identity")
    check(packet["identity"]["selection"] == "all", "partial build")
    check(sorted(packet["identity"]["old"]) == info["systems"], "original inputs")
    check(packet["budget"] == dict(trust=0, axioms=info["axioms"]), "proof budget")
    check(packet["roots"] == [info["terminal"]] and
          packet["modules"][-1] == info["terminal"], "joint endpoint")
    check(packet["counts"][info["terminal"]] == [1, 1], "joint theorem")
    check(len(packet["modules"]) == len(set(packet["modules"])) == info["modules"], "module list")
    count = Counter(k.partition("-")[0] if "-" in k else k.rsplit(".", 1)[-1]
                    for k in packet["events"])
    check(dict(count) == info["events"], "verification steps")
    check(sorted(packet["proofs"]) == info["claims"] and info["target"] in packet["proofs"],
          "target list")
    check(all(v == info["axioms"] for v in packet["proofs"].values()), "axiom sets")
    totals = [sum(row[i] for row in packet["counts"].values()) for i in (0, 1)]
    check(totals == [info["declarations"], info["theorems"]], "counts")


def verify(info, packet):
    summary(info, packet)
    source, plan = driver.inventory(HERE.parent.parent, "all")
    result = driver.validate(packet, plan, source.wide)
    for k in ("modules", "declarations", "theorems"):
        check(result[k] == info[k], "inventory " + k)
    check(sorted(result["claims"]) == info["claims"] and result["roots"] == [info["terminal"]],
          "missing claim")
    print("VERIFIED", info["target"], info["events"], flush=True)


if __name__ == "__main__":
    verify(*read((HERE / "Index.json").read_bytes(), (HERE / "Receipt.b64").read_bytes()))
