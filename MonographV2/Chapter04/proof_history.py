"""Verify upstream source identity, compatibility changes and saved replay transcripts."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re

TAU_COMMIT = "34fa879e967603321a026f88f7a44de1d8eca45a"
NOTICE = b"\n-- Modified from the Tau Ceti revision in NOTICE.md for Lean 4.37.1 compatibility.\n"


def require(ok, name):
    if not ok:
        raise ValueError(name)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def proof_input(mod, raw, row):
    if not mod.startswith("TauCeti."):
        require("tau" not in row, mod)
        return raw
    origin = row["tau"]
    if "distributed" in origin:
        require(digest(raw) == origin["distributed"] and raw.endswith(NOTICE), f"{mod} port notice")
        raw = raw[:-len(NOTICE)]
        lines = raw.decode("utf8").splitlines(True)
        bound = len(lines)
        for a, b, replacement in reversed(origin["restore"]):
            require(0 <= a <= b <= bound, f"{mod} source adaptation")
            lines[a:b] = replacement.splitlines(True)
            bound = a
        original = "".join(lines).encode("utf8")
    else:
        original = raw
    require(blob(original) == origin["blob"], f"{mod} upstream Git object")
    return raw


def check_history(here, pack, validator):
    info = pack["historical"]
    f = here / "Evidence" / "historical.json"
    content = f.read_bytes().replace(b"\r\n", b"\n")
    require(digest(content) == info["digest"], "historical records")
    rows = json.loads(content)
    require(len(rows) == info['count'], 'record count')
    bound = {k for k, r in pack["reused"].items() if r.get("historical_record")}
    require(set(rows) == bound, "historical coverage")
    for mod, rec in pack["reused"].items():
        if mod.startswith(("OrderedB.", "ReflectionB.")):
            link = rec["original"]
            require(link["source"] == pack["sources"][mod]["sha256"], f"{mod} shared source")
            require(link["object"] == pack["objects"][mod], f"{mod} shared object")
            for key in ("receipt", "index", "strict"):
                require(re.fullmatch(r"[a-f0-9]{64}", link[key]), f"{mod} shared {key}")
        if "historical_hashes" in rec:
            require(mod in rows, f"{mod} missing linked records")
    for mod, rec in rows.items():
        text = rec["receipt"]
        require(digest(text.encode()) == rec["sha256"], f"{mod} historical receipt")
        require(pack["reused"][mod]["historical_record"] == rec["sha256"], f"{mod} receipt link")
        mode = rec.get("mode", "hashes")
        require(mode in ("hashes", "sha256-section", "json-pair"), mod)
        if mode == "json-pair":
            first = json.loads(text)
            second = json.loads(rec["replay_meta"])
            require(rec["replay_meta_hash"] == digest(rec["replay_meta"].encode()), mod)
            require(first["exit"] == second["exit"] == 0, f"{mod} earlier return status")
            require(first["module"] == second["module"] == mod, f"{mod} earlier module names")
            require(first["object"] == second["object"], f"{mod} earlier object identity")
            hashes = (first["source"], first["object"], first["log"], second["log"])
        else:
            entries = [line.split() for line in text.splitlines()]
            require(len(entries) == 4 and all(len(e) == 2 for e in entries), mod)
            hashes, labels = zip(*entries)
            require(all(re.fullmatch(r"[\w./-]+", name) for name in labels), f"{mod} filenames")
        if "source" in rec:
            require(rec["source"] == hashes[0] and rec["object"] == hashes[1], mod)
        require(hashes[0] == pack["sources"][mod]["sha256"], f"{mod} historical source")
        require(hashes[1] == pack["objects"][mod], f"{mod} historical object")
        previous = pack["reused"][mod]
        if "historical_hashes" in previous:
            require(previous["historical_hashes"] == list(hashes[2:]), f"{mod} historical link")
        for i, k in enumerate(("elaboration", "kernel"), start=2):
            log = rec[k]
            require(digest(log.encode()) == hashes[i], f"{mod} historical {k}")
            validator(log)
        require("replaying " + mod in rec["kernel"].splitlines(), f"{mod} history kernel")
    tau = pack.get("upstream")
    if not tau:
        require(not any(m.startswith("TauCeti.") for m in pack["sources"]), "missing Tau Ceti provenance")
        return
    require(tau["commit"] == TAU_COMMIT, "upstream commit")
    base = here / "Lean" / "TauCeti"
    for name in ("LICENSE", "NOTICE.md"):
        require(tau[name] == digest((base / name).read_bytes().replace(b"\r\n", b"\n")), name)
    require(all(r["sha256"] == pack["sources"][k]["sha256"] for k, r in tau["modified"].items()),
            "adaptation index hash")
    require(set(tau["modified"]) == {k for k, r in pack["sources"].items() if "distributed" in r.get("tau", {})},
            "adaptation inventory")



PREVIOUS = {
    "ABCCommon": "def565e6d472898ec74fc00c757fb3b8cb4ee615f9ccdba63a7f2945978878a5",
    "AHistory": "a7a73a2ca07793196e45461575dbe39ede92f65bc6fc92ba532171bf630290e6",
    "MeanPair": "ade3cffe629ab6e5c8b9dfa192814cadc8441b940890e8f45133aee0935937b4",
    "PairRows": "b6df6a848ab9c57d3d4ed04fe4b3d3d338e98a042e000aa6fc955c6f6b87b54f",
    "PairPrefix": "016d1b301dbbff9b96b56c1e4712780b268a983d67dcb5b09399845c188fc818",
    "PairB": "d409767fc0e205dfd3015d544430210c37ac4444d58675ee149ea89d1f4a00f9",
    "PairC": "52efde7bf12e6d434847224f1395e534438907c9494545af86692495868fd059",
    "OrderedB": "1d88e5eff3e1bea3bfe82375217d305a1cacf845c7d0ff7b914c15a2114ad54d",
    "ReflectionB": "be7eff10bfb7e78835b5b4436d7502aa09294e6beee7b182a52e20a0d354b8e7"
}


def check_previous(here, pack):
    records = pack["previous"]
    require(set(records) == set(PREVIOUS), "earlier formalization receipts")
    for group, expected in PREVIOUS.items():
        link = records[group]
        raw = (here / "Evidence" / "Previous" / (group + ".json")).read_bytes().replace(b"\r\n", b"\n")
        require(digest(raw) == expected == link["sha256"], f"{group} earlier audit")
        require(blob(raw) == link["blob"], f"{group} earlier file")
        audit = json.loads(raw)
        require(audit["lean"] == pack["lean"] and audit["mathlib"] == pack["mathlib"],
                f"{group} earlier toolchain")
        require(audit["trust"] == 0 and set(audit["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"},
                f"{group} earlier proof settings")
        names = sorted(m for m in pack["sources"] if m.startswith(group + "."))
        require(names == link["used"] and set(names) <= set(audit["replayed"]), f"{group} replay set")
        require(set(names) <= set(pack["reused"]), f"{group} earlier input")
        for m in names:
            require(audit["sha256"][m] == pack["sources"][m]["sha256"], f"{m} earlier input digest")
        for m, value in audit.get("upstream_sha256", {}).items():
            if m in pack["sources"]:
                require(pack["sources"][m]["sha256"] == value, f"{m} earlier imported input")
