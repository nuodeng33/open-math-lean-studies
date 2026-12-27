"""Check the archived Lean 4.37.1 proof of system 193 against its sources."""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
CASE = HERE.parent / "Short193"
REPO = HERE.parent.parent
INDEX = "a965632fd4ea6d80c795c739bd5e78f59fa27dd8af00516c10ccab648476309a"


def require(ok, what):
    if not ok:
        raise ValueError(what)


def pin(contents, expected, label):
    require(sha256(contents).hexdigest() == expected, label)
    return contents


def read(index, receipt):
    info = json.loads(pin(index.replace(b"\r\n", b"\n"), INDEX, "receipt index"))
    require(info["case"] == "193" and info["characteristic"] == 31, "wrong field")
    require(len(receipt) == info["receipt_bytes"], "receipt length")
    pin(receipt, info["receipt_sha256"], "receipt digest")
    entry = CASE / "replay.py"
    pin(entry.read_bytes().replace(b"\r\n", b"\n"), info["driver"], "proof driver")
    spec = importlib.util.spec_from_file_location("short193", entry)
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    j, plan, case, files = driver.load(REPO, "193")
    require(j.PIN == info["plan"] and plan["source_manifest"] == info["source_manifest"], "plan")
    require(case["row_sha256"] == info["row_sha256"] and case["generators"] == 21, "original input")
    require(list(case["goals"]) == ["b", "w", "g", "r"], "coordinates")
    require(list(case["goals"].values()) + case["stronger"] == info["goals"], "original targets")
    return info, driver, j, plan, case, files, j.unpack(receipt)


def verify(info, driver, j, plan, case, files, data):
    require(data["identity"]["lean"] == info["toolchain"], "version")
    require(len(data["order"]) == info["modules"] and data["order"][-1] == info["last"],
            "module count or terminal module")
    size = driver.verify(j, "193", plan, case, files, data)
    require(size == (info["declarations"], info["theorems"]), "audited counts")
    require(len([k for k in data["logs"] if k.startswith("Kernel")]) == info["batches"], "batches")
    sets = sorted({tuple(xs) for xs in data["axioms"].values()})
    require([list(xs) for xs in sets] == info["axiom_sets"], "axioms")
    return size


def load():
    return read((HERE / "Index.json").read_bytes(), (HERE / "Receipt.b64").read_bytes())


if __name__ == "__main__":
    args = load()
    count, thms = verify(*args)
    print("Verified 193 against the original rows.", args[0]["modules"], "modules,",
          count, "declarations,", thms, "theorems and both original-system consequences.")
