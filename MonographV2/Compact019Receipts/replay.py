"""Verify the completed 019 run, including the stock checker on the original goal."""
from pathlib import Path
import hashlib
import importlib.util
import json

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "Compact019"
INDEX = "9a346c15f064d76db215072a191ac0fbe2e9166bf01c155692118e91a27eed59"


def require(valid, msg):
    if not valid:
        raise ValueError(msg)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def open_record(index, receipt):
    index = index.replace(b"\r\n", b"\n")
    require(digest(index) == INDEX, "index")
    info = json.loads(index)
    require(len(receipt) == info["receipt_bytes"] and digest(receipt) == info["receipt_sha256"],
            "transcript digest")
    entry = SOURCE / "replay.py"
    require(digest(entry.read_bytes().replace(b"\r\n", b"\n")) == info["identity"]["driver"],
            "driver digest")
    spec = importlib.util.spec_from_file_location("complete019", entry)
    r = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(r)
    require(r.PIN == info["plan"] and r.GOAL == info["goal"] and
            r.ORIGIN == info["original_sha256"], "system identity")
    j, plan, graph, files = r.load(HERE.parent.parent, "all")
    for n in ("Prepare", "Final"):
        direct = (HERE / "Lean/NW019T" / (n + ".lean")).read_bytes().replace(b"\r\n", b"\n")
        require(direct == files["NW019T." + n], "linked source " + n)
    require(plan["root"] == info["endpoint"] and list(files)[-1] == plan["root"], "endpoint")
    require(info["variables"] == list("dxfhvutsrc") and plan["nvars"] == 10 and
            plan["modulus"] == info["characteristic"] == 31 and plan["id"] == 19,
            "original input")
    return info, r, j, plan, graph, files, j.unpack(receipt)


def verify(info, r, j, plan, graph, files, packet):
    require(packet["identity"] == info["identity"] and packet["compiler"] == info["compiler"],
            "compiler and options")
    logs = packet["logs"]
    require(len(logs) == info["commands"], "command count")
    probes, runs = r.inventory(j, plan, list(files))
    require(len(probes) == info["audits"] and len(runs) == info["kernel_batches"], "batch count")
    require(runs["Stock"] == ["NW019T.Prepare", "NW019T.Final"], "stock scope")
    totals = r.verify(j, plan, graph, files, "all", packet)
    require(totals == (info["modules"], info["declarations"], info["theorems"]), "totals")
    terms = j.axioms(logs[info["endpoint"] + ".strict"], [r.GOAL])
    require(terms == {r.GOAL: info["axioms"]}, "endpoint axioms")
    return totals


if __name__ == "__main__":
    data = open_record((HERE / "Index.json").read_bytes(), (HERE / "all.b64").read_bytes())
    print("VERIFIED 019", verify(*data), data[0]["goal"])
