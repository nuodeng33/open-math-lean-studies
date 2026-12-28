"""Check the dependencies, signatures and kernel transcript of the joint proof."""
import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location("mass_records", Path(__file__).with_name("replay.py"))
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def main():
    data, info, plane, summary, base = r.inputs()
    r.validate(data, info, plane, summary, base)
    sample = "SecondActualEven"
    tests = [
        ("run", ("run",), "0"),
        ("revision", ("revision",), "0"*40),
        ("statement", ("audit", "command"), []),
        ("truncated replay", ("kernel",), base["kernel"][:-1]),
        ("reversed replay", ("kernel",), list(reversed(base["kernel"]))),
        ("direction inputs", ("tables", "direction"), {}),
        ("objects outside plan", ("tables", "second"), {}),
        ("product", ("products", "FirstPoleTiedCertificate", ".olean"), "0"*64),
        ("product table", ("tables", "plane", "OrderedPlaneSection", ".olean"), "0"*64),
        ("source", ("sources", sample), "0"*64),
        ("missing imports", ("products",), {}),
        ("compiler", ("identity", "compiler"), "0"*64),
        ("replay command", ("kernel", 0, "command"), ["-v", "OrderedPlaneSection"]),
        ("replay output", ("kernel", 0, "output"), ""),
        ("return code", ("kernel", 0, "exit"), 1),
        ("skipped kernel", ("kernel",), []),
        ("inspection", ("probe",), "1"*64),
        ("invalid statement", ("audit", "output"), "error: incomplete"),
        ("missing build", ("builds",), {}),
        ("strict proof", ("builds", sample, "output"), "sorryAx"),
    ]
    for label, path, replacement in tests:
        here = base
        for k in path[:-1]:
            here = here[k]
        k = path[-1]
        keep = here[k]
        here[k] = replacement
        try:
            r.validate(data, info, plane, summary, base)
        except ValueError:
            continue
        else:
            raise RuntimeError("accepted " + label)
        finally:
            here[k] = keep
    print("Rejected", len(tests), "alterations of the joint proof")


if __name__ == "__main__":
    main()
