"""Reject incomplete or inconsistent plane and section evidence."""
from copy import deepcopy
import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location("saved_planes", Path(__file__).with_name("replay.py"))
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def main():
    data = r.kernel.planes.inputs()
    files = r.read()
    r.verify(data, *files)
    baseline = r.kernel.stock.unpack(files[-1])
    checks = 0

    def reject(label, test, *args):
        nonlocal checks
        try:
            test(*args)
        except ValueError:
            checks += 1
            return
        raise RuntimeError("unexpected success " + label)

    for i in range(3):
        tampered = list(files)
        tampered[i] += b" "
        reject("changed file", r.verify, data, *tampered)

    bad_hash = "0" * 64
    changes = [
        ("missing product", lambda v: v["products"].pop(r.kernel.FINAL)),
        ("extra product", lambda v: v["products"].update(Extra={".olean":bad_hash})),
        ("wrong object", lambda v: v["products"][r.kernel.FINAL].update({".olean":bad_hash})),
        ("wrong checker", lambda v: v.update(checker=bad_hash)),
        ("wrong compiler", lambda v: v["identity"].update(compiler=bad_hash)),
        ("wrong branch", lambda v: v.update(source_build="0"*40)),
        ("missing library", lambda v: v["identity"]["pins"].pop("mathlib")),
        ("wrong audit", lambda v: v.update(probe=bad_hash)),
        ("drop trust flag", lambda v: v["audit"]["command"].remove("--trust=0")),
        ("omitted target", lambda v: v["audit"].update(text="")),
        ("forbidden axiom", lambda v: v["audit"].update(text=v["audit"]["text"].replace("propext","sorryAx"))),
        ("missing replay", lambda v: v["kernel"].pop()),
        ("duplicate replay", lambda v: v["kernel"].append(deepcopy(v["kernel"][0]))),
        ("reordered replay", lambda v: v["kernel"].reverse()),
        ("failed command", lambda v: v["kernel"][0].update(exit=1)),
        ("truncated replay", lambda v: v["kernel"][0].update(text="")),
        ("reassigned commands", lambda v: v["kernel"][0].update(command=v["kernel"][1]["command"])),
        ("different output", lambda v: v["kernel"][0].update(text=v["kernel"][1]["text"])),
    ]
    for desc, edit in changes:
        other = deepcopy(baseline)
        edit(other)
        reject(desc, r.kernel.verify, data, other)
    print("Rejected", checks, "alterations")


if __name__ == "__main__":
    main()
