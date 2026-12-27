"""Validate additional independent replays tied to earlier strict build stamps."""
from collections import Counter
import hashlib
import re


def require(truth, msg):
    if not truth:
        raise ValueError(msg)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def check_shared(here, pack, inspected, validator):
    win = pack["shared_rechecks"]
    expected = {"AScalar": 25, "PairBReal": 12, "PairCReal": 15, "BCScalar": 10, "BCWire": 9}
    names = {m for m in pack["sources"] if m.split(".")[0] in expected}
    require(Counter(m.split(".")[0] for m in names) == expected, "shared source package counts")
    require(set(win["records"]) == names <= inspected, "shared declaration coverage")
    require(names <= set(pack["reused"]), "shared compiler record")
    require(win["flags"] == pack["flags"] and win["threads"] == 1, "shared compiler settings")
    require(re.fullmatch(r"[a-f0-9]{64}", win["driver"]), "prior build driver identity")
    for m in names:
        row = win["records"][m]
        require(row["source"] == pack["sources"][m]["sha256"], f"{m} shared input")
        require(row["stamp"] == digest(row["source"].encode()), f"{m} build stamp")
        require(row["obj"][".olean"] == pack["objects"][m], f"{m} shared primary object")
        require(set(row["obj"]) == {".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"},
                f"{m} companion inventory")
        require(all(re.fullmatch(r"[a-f0-9]{64}", v) for v in row["obj"].values()), f"{m} companion hash")
        require(row["deps"] == {d: pack["objects"][d] for d in pack["sources"][m]["imports"]},
                f"{m} shared dependency")
    selected = []
    for key, item in win["replays"].items():
        if re.fullmatch(r"[A-Za-z]+[.]Part[0-9]{2}", key):
            start = 3 * int(key[-2:])
            pack_prefix = key.split(".")[0] + "."
            group = sorted(n for n in names if n.startswith(pack_prefix))[start:start+3]
            require(2 <= len(group) <= 3, f"{key} sequential replay count")
        else:
            group = sorted(m for m in names if m == key or m.startswith(key + "."))
        require(group and sorted(item["group"]) == group, f"{key} exact checker target")
        log = item["replay"]
        require(log["exit"] == 0 and log["file"] == key + ".rechecked.txt", f"{key} replay status")
        data = (here / "Evidence" / log["file"]).read_bytes().replace(b"\r\n", b"\n")
        require(log["sha256"] == digest(data), f"{key} checker log")
        text = data.decode("utf8")
        validator(text)
        require(sorted(re.findall(r"^replaying (\S+)$", text, re.M)) == group, f"{key} checker membership")
        selected.extend(group)
    require(sorted(selected) == sorted(names), "shared replay coverage")
