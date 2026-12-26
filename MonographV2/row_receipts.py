"""Verify independent central-case builds against the pinned integer programs."""
from __future__ import annotations

from pathlib import Path
import json
import re

import central_rows as rows
import replay

ROOT = Path(__file__).resolve().parent
FOLDER = ROOT / "Evidence/RowChecks"
PINS = {
    "02": "eb60efe4a2064d22ec52198aa32dc666d28ee0502a97ca172ec3143133cb0470",
    "03": "4327f06416706052a8532ea71f6a654d9c3e368d426828b7d9bd365869d6a913",
    "07": "0279c721f6964cbe8488f7829d5827dbcba51ca38712051418b375ea952088de",
    "08": "4e5226ecaf9fc18b17ace53351bb0d12fac61852ed84b3445bc3ad1c7ad40991",
    "09": "c147fcc96d857a4f780144f257de3408d22f404e65e756408c81bb1deef0c99a",
    "10": "04994990dad1db9c015ad6aceb8ef0e4b0b0bf0e35453ce29d67919934f99efd",
}
check, digest, data = rows.check, rows.digest, rows.data


def verify_report(report, tag, plan, logs, common):
    files = rows.layout(int(tag), plan)
    source, required = rows.inspection(tag, files, plan)
    check(report["case"] == tag and report["plan"] == rows.PIN, "case input")
    check(replay.LEAN in report["lean"] and "4.37.1" in report["lean"], "Lean version")
    check(report["inspection"] == digest(source), "inspection program")
    check(set(report["objects"]) == set(report["modules"]) == set(files), "module closure")
    check(sorted(report["replayed"]) == sorted(files), "kernel coverage")
    kernel = logs["Kernel.log"]
    check(digest(kernel) == report["kernel_log"], "kernel digest")
    check(kernel.decode().splitlines() == ["replaying " + m for m in report["replayed"]],
          "kernel log")
    audit = logs["Inspect.log"]
    check(digest(audit) == report["inspection_log"], "inspection log")
    for log in logs.values():
        check(not re.search(rb"\b(?:sorryAx|Lean\.ofReduce\w+|PANIC|error:|warning:)", log),
              "unexpected diagnostic")
    modules, endpoints = replay.validate_audit(audit.decode("utf8"), set(files))
    check(modules == report["modules"], "declaration table")
    check(endpoints == report["endpoints"] and set(endpoints) == set(required), "endpoints")
    for name, rec in report["objects"].items():
        check(rec["source"] == plan["sources"][name] == digest(files[name]), name + " source")
        check(re.fullmatch("[a-f0-9]{64}", rec["object"]), name + " object")
        check(digest(logs[name + ".strict.log"]) == rec["log"], name + " strict log")
        if name in common:
            check(rec["source"] == common[name]["source"] and
                  rec["object"] == common[name]["object"], name + " shared dependency")
    return modules


def verify(tag, plan, common):
    here = FOLDER / tag
    receipt = data(here / "verified.json")
    check(digest(receipt) == PINS[tag], "receipt " + tag)
    report = json.loads(receipt)
    logs = {f.name: data(f) for f in here.glob("*.log")}
    check(set(logs) == {m + ".strict.log" for m in report["objects"]} |
          {"Kernel.log", "Inspect.log"}, "proof log inventory")
    modules = verify_report(report, tag, plan, logs, common)
    print(f"Case {tag}: {len(modules)} kernels, {sum(r[0] for r in modules.values())} declarations, "
          f"{sum(r[1] for r in modules.values())} theorem entries.")
    return report


def union_index(reports, plan, common):
    """Merge only authenticated case records with the exact same imports."""
    check(set(reports) == set(PINS), "case coverage")
    objects, sources, modules = {}, {}, {}
    roots = []
    for tag, report in sorted(reports.items()):
        order = [*rows.BASE, *plan["targets"][tag]]
        check(tag == report["case"] and set(order) == set(report["objects"]), "case closure")
        roots.append(order[-1])
        for m in order:
            item = report["objects"][m]
            check(item["source"] == plan["sources"][m], m + " plan mismatch")
            check(item["object"] == objects.setdefault(m, {"object": item["object"]})["object"],
                  m + " conflicting import")
            check(report["modules"][m] == modules.setdefault(m, report["modules"][m]),
                  m + " inconsistent declaration counts")
            sources[m] = item["source"]
            if m in common:
                check(common[m]["source"] == item["source"] and common[m]["object"] == item["object"],
                      m + " cross-platform mismatch")
    order, files = replay.closure(roots)
    check(set(order) == set(objects), "unreachable module")
    check(sources == {n: digest(buf) for n, buf in files.items()}, "transitive sources")
    return dict(lean=replay.LEAN, mathlib=replay.MATHLIB, plan=rows.PIN, receipts=PINS,
                flags=rows.STRICT, roots=roots, objects=objects, sources=sources, modules=modules)


def assemble():
    plan = rows.inventory()
    common = replay.read_packet("Central")[0]["objects"]
    check({d.name for d in FOLDER.iterdir() if d.is_dir()} == set(PINS), "case inventory")
    reports = {tag: verify(tag, plan, common) for tag in sorted(PINS)}
    return union_index(reports, plan, common)


def checked_index():
    expected = assemble()
    check(replay.read(FOLDER / "manifest.json") == expected, "case union")
    return expected


def main():
    index = checked_index()
    print(f"Verified {len(index['roots'])} cases with {len(index['objects'])} distinct modules.")
    print("Checked the saved logs and source identities. No Lean invocation.")


if __name__ == "__main__":
    main()
