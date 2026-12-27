"""Reject malformed, incomplete and inconsistent axis evidence."""
from copy import deepcopy
import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location("signed_boxes_records", Path(__file__).with_name("replay.py"))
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
    data = r.boxes.inputs()
    parts = r.read()
    r.validate(data, parts)
    count = 0
    for k in r.boxes.PARTS:
        n = r.boxes.selection(data, k)[1][0]
        count += reject(lambda x: r.check_part(data, k, x), parts[k], [
            ("missing box", lambda v: v[0]["products"].pop(n)),
            ("different axis", lambda v: v[0].update(part="other")),
            ("missing output", lambda v: v[0]["products"][n].pop(".olean")),
            ("changed checker", lambda v: v[0].update(checker="0"*64)),
            ("hidden error", lambda v: v[0]["strict"][n].update(exit=1)),
            ("lost axis theorem", lambda v: v[0]["strict"][n].update(log="")),
            ("different product", lambda v: v[0]["strict"][n].update(result="1"*64)),
            ("missing audit", lambda v: v[0]["audit"].update(text="")),
            ("different probe", lambda v: v[0].update(probe="0"*64)),
            ("failed batch", lambda v: v[0]["kernel"][0].update(exit=1)),
            ("missing name", lambda v: v[0]["kernel"][0].update(text="")),
            ("changed switch", lambda v: v[0]["kernel"][0]["command"].remove("-v")),
            ("missing batch", lambda v: v[0]["kernel"].pop()),
            ("inconsistent acceptance", lambda v: v[1].update({"Accepted.json": b"{}"})),
            ("inconsistent transcript", lambda v: v[1].update({"Kernel.json": b"[]"})),
        ])
    m = r.boxes.CORE
    count += reject(lambda v: r.coverage(data, v), parts, [
        ("shared product", lambda v: v["Box1"][0]["products"][m].update({".olean": "0"*64})),
        ("lost product", lambda v: v["Box3"][0]["products"].pop(m)),
    ])
    print("Signed certificate rejection tests", count)


if __name__ == "__main__":
    main()
