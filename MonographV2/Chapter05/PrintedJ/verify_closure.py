"""Check the transitive kernel coverage for the two printed Jacobians."""
import baseline as b
import jobs

PROGRAM = "ea16d8a9454b8c147ffc7506627493a61c70cd6eff78fe098ff19a30d607e5f7"
BASIS = "33fea23614bd9103cb62067d123439fb6485f4d14187fb81ce9ac4af3fc87840"


def coverage(plan, builds, record):
    b.check(set(builds) == {"1", "6"}, "both rows required")
    base = b.validate_replay(record, plan, builds["1"])
    joint = {}
    for tag, item in sorted(builds.items()):
        b.check(base == b.base_table(plan, item), "supporting objects " + tag)
        b.same_closure(item["objects"], joint)
        b.check(set(item["replayed"]).isdisjoint(base), "group overlap")
        b.check(set(item["replayed"]) | set(base) == set(item["objects"]), "kernel scope")
        b.check(len(item["objects"]) == 119, "closure size")
        joint.update(item["objects"])
    b.check(len(joint) == 130, "joint closure")
    return joint


def main():
    b.check(b.digest((b.ROOT / "baseline.py").read_bytes()) == PROGRAM, "baseline driver")
    plan, builds = b.saved_proofs()
    raw = (b.PROOFS / "base1.json").read_bytes()
    b.check(b.digest(raw) == BASIS and b.packed(b.parse(raw)) == raw, "original transcript")
    data = coverage(plan, builds, b.parse(raw))
    for tag, item in sorted(builds.items()):
        b.check(item["target"] == jobs.TARGET.format(tag), "target")
        print("Full kernel coverage", tag, item["target"], len(item["objects"]))
    print(len(data), "distinct project modules in the union of both dependency closures.")


if __name__ == "__main__":
    main()
