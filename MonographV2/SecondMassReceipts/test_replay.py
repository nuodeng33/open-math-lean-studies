"""Reject malformed, incomplete and inconsistent second-pencil evidence."""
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
    data = r.mass.inputs()
    all_parts = r.read()
    r.validate(data, all_parts)
    count = 0
    for k in r.PARTS[:-1]:
        n = r.pk.endpoint(k)[0]
        count += reject(lambda packet: r.parent(data, k, packet), all_parts[k], [
            ("missing module", lambda v: v[0]["products"].pop(n)),
            ("output digest", lambda v: v[0]["products"][n].update({".olean": "0"*64})),
            ("wrong revision", lambda v: v[0].update(source_build="0"*40)),
            ("wrong environment", lambda v: v[0]["identity"].update(compiler="0"*64)),
            ("wrong checker", lambda v: v[0].update(checker="0"*64)),
            ("changed audit", lambda v: v[0].update(probe="0"*64)),
            ("failed audit", lambda v: v[0]["audit"].update(exit=1)),
            ("missing batch", lambda v: v[0]["kernel"].pop()),
            ("empty replay", lambda v: v[0]["kernel"][0].update(text="")),
            ("silent mode", lambda v: v[0]["kernel"][0]["command"].remove("-v")),
            ("wrong summary", lambda v: v[1].update({"Accepted.json": b"{}"})),
            ("changed log", lambda v: v[1].update({"Kernels.json": b"[]"})),
        ])
    n = next(iter(data[6]["axis"]))
    count += reject(lambda packet: r.result(data, packet), all_parts["application"], [
        ("missing dependency", lambda v: v[0]["table"].pop(n)),
        ("output changed", lambda v: v[0]["table"][n].update({".olean": "0"*64})),
        ("source mismatch", lambda v: v[0].update(source="0"*64)),
        ("missing compiled theorem", lambda v: v[0]["output"].pop(".olean")),
        ("weaker trust", lambda v: v[0]["strict"]["command"].remove("--trust=0")),
        ("failed compilation", lambda v: v[0]["strict"].update(exit=2)),
        ("bad axiom list", lambda v: v[0]["strict"].update(output="")),
        ("wrong inspection", lambda v: v[0].update(probe="0"*64)),
        ("audit failure", lambda v: v[0]["audit"].update(exit=1)),
        ("missing replay", lambda v: v[0]["replay"].pop()),
        ("failed replay", lambda v: v[0]["replay"][0].update(exit=1)),
        ("missing name", lambda v: v[0]["replay"][0].update(output="")),
        ("incomplete report", lambda v: v[1].update({"Report.json": b"{}"})),
    ])
    count += reject(lambda packet: r.coverage(data, packet), all_parts, [
        ("missing parent input", lambda v: v["axis"][0]["products"].pop(n)),
        ("different parent", lambda v: v["application"][0]["table"][n].update({".olean": "1"*64})),
        ("extra object", lambda v: v["application"][0]["table"].update(Unexpected={})),
    ])
    print("Second pencil rejection tests", count)


if __name__ == "__main__":
    main()
