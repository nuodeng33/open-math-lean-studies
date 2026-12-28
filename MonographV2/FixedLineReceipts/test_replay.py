"""Reject malformed, incomplete and inconsistent fixed coefficient evidence."""
from copy import deepcopy
import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location("fixed_line_records", Path(__file__).with_name("replay.py"))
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
    data = r.lines.inputs()
    parts = r.read()
    r.validate(data, parts)
    n = r.lines.FINAL
    count = 0
    for k in r.lines.STAGES:
        count += reject(lambda item: r.check_part(data, k, item), parts[k], [
            ("wrong provenance", lambda v: v[0].update(base="0"*40)),
            ("wrong compiler", lambda v: v[0]["identity"].update(compiler="0"*64)),
            ("wrong checker", lambda v: v[0].update(checker="0"*64)),
            ("wrong product", lambda v: v[0]["products"][n].update({".olean":"0"*64})),
            ("missing input", lambda v: v[0]["products"].pop(n)),
            ("wrong program", lambda v: v[0].update(probe="0"*64)),
            ("missing endpoint", lambda v: v[0]["endpoint"].update(text="")),
            ("failed audit", lambda v: v[0]["inspections"][0]["run"].update(exit=1)),
            ("changed probe", lambda v: v[0]["inspections"][0].update(input="0"*64)),
            ("missing table", lambda v: v[0]["inspections"][0]["run"].update(text="")),
            ("wrong trust", lambda v: v[0]["inspections"][0]["run"]["command"].remove("--trust=0")),
            ("absent proof", lambda v: v[0]["assembly"].pop(n)),
            ("earlier statement", lambda v: v[0]["assembly"][n].update(text="")),
            ("missing signed table", lambda v: v[0]["assembly"][r.lines.TABLE].update(exit=1)),
            ("lost batch", lambda v: v[0]["kernel"].pop()),
            ("failed replay", lambda v: v[0]["kernel"][0].update(exit=1)),
            ("renamed input", lambda v: v[0]["kernel"][0]["command"].append("Other")),
            ("missing replay", lambda v: v[0]["kernel"][0].update(text="")),
            ("changed result", lambda v: v[1].update({"Accepted.json": b"{}"})),
            ("changed log", lambda v: v[1].update({"Kernel.json": b"[]"})),
        ])
    count += reject(lambda v: r.coverage(data, v), parts, [
        ("inconsistent outputs", lambda v: v["Lines"][0]["products"][n].update({".olean":"0"*64})),
        ("absent chart", lambda v: v["Lines"][0]["products"].pop("AllAxes56.Core")),
    ])
    print("Fixed line rejection tests", count)


if __name__ == "__main__":
    main()
