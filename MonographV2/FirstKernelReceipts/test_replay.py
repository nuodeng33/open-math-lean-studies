"""Reject malformed, incomplete and inconsistent first-pencil evidence."""
from copy import deepcopy
import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location("second_mass_records", Path(__file__).with_name("replay.py"))
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def reject(run, packet, changes):
    for label, change in changes:
        value = deepcopy(packet)
        change(value)
        try:
            run(value)
        except ValueError:
            continue
        raise RuntimeError("accepted " + label)
    return len(changes)


def main():
    data = r.first.inputs()
    records = r.read()
    r.validate(data, records)
    count = 0
    for k in r.first.PARTS:
        n = data[6][k][0]
        count += reject(lambda item: r.check_part(data, k, item), records[k], [
            ("missing object", lambda v: v[0]["files"].pop(n)),
            ("changed output", lambda v: v[0]["files"][n].update({".olean": "0"*64})),
            ("changed selection", lambda v: v[0].update(selection="0"*64)),
            ("changed source build", lambda v: v[0].update(base="0"*40)),
            ("compiler version", lambda v: v[0]["identity"].update(lean="other")),
            ("checker change", lambda v: v[0].update(checker="0"*64)),
            ("failed replay", lambda v: v[0]["kernel"][0].update(exit=1)),
            ("repeated batch", lambda v: v[0]["kernel"].append(v[0]["kernel"][0])),
            ("missing batch", lambda v: v[0]["kernel"].pop()),
            ("no module names", lambda v: v[0]["kernel"][0].update(text="")),
            ("changed command", lambda v: v[0]["kernel"][0]["command"].remove("-v")),
            ("unexpected argument", lambda v: v[0]["kernel"][0]["command"].append("Unexpected")),
            ("incorrect result", lambda v: v[1].update({"Accepted.json": b"{}"})),
            ("inconsistent logs", lambda v: v[1].update({"Kernel.json": b"[]"})),
        ])
    shared = next(iter(set(data[7]["left"]) & set(data[7]["right"])))
    count += reject(lambda v: r.coverage(data, v), records, [
        ("missing import", lambda v: v["left"][0]["files"].pop(shared)),
        ("incompatible imports", lambda v: v["right"][0]["files"][shared].update({".olean": "1"*64})),
    ])
    print("First pencil rejection tests", count)


if __name__ == "__main__":
    main()
