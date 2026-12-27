"""Exercise the joined audit, prior objects, changed dependencies and stock batches."""
from pathlib import Path
import runpy
from types import SimpleNamespace

r = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name("replay.py"))))


def main():
    info, refs, e, batches, end = r.packet()
    data = r.j.inputs()
    r.verify(info, refs, e, batches, end, data)
    count = 0

    def reject(record=e, runs=batches, prior=refs, summary=end):
        nonlocal count
        try:
            r.verify(info, prior, record, runs, summary, data)
        except (ValueError, TypeError, KeyError, AttributeError, IndexError, RuntimeError):
            count += 1
            return
        raise ValueError("invalid joined record accepted")

    def replace(mapping, key, value):
        return {**mapping, key: value}

    for name in ("identity", "checker", "claims", "audit", "kernel", "sources", "products",
                 "counts", "receipt_hashes", "revision", "run", "reduction", "builds", "probe"):
        reject(replace(e, name, None))
    reject(replace(e, "changed", e["changed"][1:]))
    reject(prior=replace(refs, "failed", [r.j.REDUCTION]))
    reject(prior=replace(refs, "results", replace(refs["results"], r.j.REDUCTION, "0"*64)))
    for n in ("NW019T.Final", "TiedBig.All", r.j.REDUCTION, r.j.FINAL):
        reject(replace(e, "sources", replace(e["sources"], n, "0"*64)))
        comp = replace(e["products"][n], ".olean", "0"*64)
        reject(replace(e, "products", replace(e["products"], n, comp)))
    for n in e["builds"]:
        command = replace(e["builds"][n], "exit", 1)
        reject(replace(e, "builds", replace(e["builds"], n, command)))
    for field in ("audit", "kernel"):
        reject(replace(e, field, replace(e[field], "output", "")))
    reject(runs=batches[:-1])
    reject(runs=list(reversed(batches)))
    for i, run in enumerate(batches):
        bad = batches.copy()
        bad[i] = replace(run, "output", "")
        reject(runs=bad)
        bad[i] = replace(run, "exit", 1)
        reject(runs=bad)
    for key in end:
        reject(summary=replace(end, key, None))
    r.verify(info, refs, e, batches, end, data)
    print("Rejected", count, "altered tied-point records")


if __name__ == "__main__":
    main()
