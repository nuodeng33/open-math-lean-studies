"""Reject drift in retained source reports and chapter references."""
from copy import deepcopy
import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location("guide", Path(__file__).with_name("replay.py"))
g = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)


def main():
    corpus = g.evidence()
    g.verify(*corpus)
    changes = [
        lambda a, b, c: c.pop(),
        lambda a, b, c: c[0].update(file="../test.lean"),
        lambda a, b, c: c[0].update(evidence="Other"),
        lambda a, b, c: c[0].update(declaration="Nonexistent"),
        lambda a, b, c: c[0].update(line="0"),
        lambda a, b, c: c[0].update(source_sha256="0"*64),
        lambda a, b, c: b["Legacy4371"].pop(),
        lambda a, b, c: b["Spectra"][0].update(axioms="test"),
        lambda a, b, c: b["RealDegrees"][0].update(line="0"),
        lambda a, b, c: a["Histories"].update(lean="other"),
        lambda a, b, c: a["Histories"].update(mathlib="other"),
        lambda a, b, c: a["ComplexChart"].update(trust=1),
        lambda a, b, c: a["Legacy4371"]["replayed"].pop(),
        lambda a, b, c: a["Spectra"]["upstream_replayed"].pop(),
        lambda a, b, c: a["TaylorProofs"].update(core_source_sha256="0"*64),
        lambda a, b, c: a["TaylorProofs"].update(package_checker_sha256="0"*64),
        lambda a, b, c: a["TaylorProofs"]["sha256"].update({"TaylorProofs.Audit":"0"*64}),
        lambda a, b, c: a["RealDegrees"].update(check_script_sha256="0"*64),
    ]
    for i, update in enumerate(changes):
        items = deepcopy(corpus)
        update(*items)
        try:
            g.verify(*items)
        except ValueError:
            continue
        raise AssertionError("accepted alteration " + str(i))
    print("Rejected", len(changes), "source and statement alterations")


if __name__ == "__main__":
    main()
