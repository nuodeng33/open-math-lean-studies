"""Exercise each chapter's source, output, audit and kernel checks."""
from copy import deepcopy
import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location("saved_records", Path(__file__).with_name("replay.py"))
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def main():
    count = 0
    for item in r.read():
        packet = r.load(item)
        data = r.build.inputs(packet[0]["chapter"])
        r.validate(item, data, *packet)
        n = data[3][-1]
        changes = [
            ("missing source", lambda v: v[0]["sources"].pop(n)),
            ("output mismatch", lambda v: v[0]["products"][n].update({".olean": "0" * 64})),
            ("wrong trust", lambda v: v[0]["strict"][n]["command"].remove("--trust=0")),
            ("reported error", lambda v: v[0]["strict"][n].update(text="error: altered")),
            ("wrong compiler", lambda v: v[0]["identity"].update(compiler="0"*64)),
            ("failed audit", lambda v: v[0]["audits"][0]["run"].update(exit=1)),
            ("missing declaration", lambda v: v[0]["audits"][0]["run"].update(text="")),
            ("wrong inspection", lambda v: v[0]["audits"][0].update(input="1"*64)),
            ("missing batch", lambda v: v[0]["kernel"].pop()),
            ("empty kernel log", lambda v: v[0]["kernel"][0].update(text="")),
            ("different revision", lambda v: v[1].update(revision="0"*40)),
            ("failed input", lambda v: v[1]["failed"].append(n)),
            ("reused compile", lambda v: v[1]["changed"].remove(n)),
            ("different inputs", lambda v: v[1]["results"].update({n: "0"*64})),
        ]
        for reason, mutate in changes:
            bad = deepcopy(packet)
            mutate(bad)
            try:
                r.validate(item, data, *bad)
            except ValueError:
                count += 1
                continue
            raise RuntimeError("accepted " + reason)
    print("Rejected", count, "altered source replay records")


if __name__ == "__main__":
    main()
