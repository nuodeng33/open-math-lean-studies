"""Check the arithmetic in the frozen MF-25 ledger using the standard library."""
import json
from fractions import Fraction
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    data = json.loads(Path(__file__).with_name("checkpoint.json").read_text(encoding="utf-8"))
    rows = data["stable_positions"]
    ids = [row["id"] for row in rows]
    require(ids == list(range(132)), "expected the complete numbered stable list")
    require(data["target_deficits"] == list(range(2, 30)), "wrong target deficits")
    require(len(data["target_valuations"]) == 28, "wrong valuation length")

    known = {}
    valuations = set()
    for row in rows:
        numerator = row["valuation_numerators"]
        denominator = row["denominator"]
        require(denominator > 0 and len(numerator) == len(data["source_coordinate_order"]),
                "invalid source valuation")
        valuations.add(tuple(Fraction(x, denominator) for x in numerator))
        value = row["parity"]
        require(value in (0, 1, None), "invalid residue modulo two")
        if value is not None:
            known[row["id"]] = value
    require(len(valuations) == len(rows), "repeated stable valuation")

    covered = set(known)
    subtotal = sum(known.values())
    for relation in data["joint_relations"]:
        members = set(relation["ids"])
        require(len(members) == len(relation["ids"]) and members <= set(ids),
                "invalid joint relation")
        require(members.isdisjoint(covered), "double-counted stable contribution")
        require(relation["sum_mod_2"] in (0, 1), "invalid joint parity")
        covered.update(members)
        subtotal += relation["sum_mod_2"]

    totals = {
        "individual": len(known),
        "individual_open": sorted(set(ids) - known.keys()),
        "accounted_in_sum": len(covered),
        "open_in_sum": sorted(set(ids) - covered),
        "known_subtotal_mod_2": subtotal % 2,
    }
    require(totals == data["recorded_totals"], "stable subtotal disagrees with the ledger")
    regions = data["nonstable"]
    remaining = sum(regions[key] for key in
                    ("possible_after_initial_tests", "solver_timeout", "enumeration_limit", "unchecked"))
    require(remaining == regions["remaining_upper_bound"], "nonstable remainder mismatch")
    require(regions["excluded_cumulative"] + remaining == regions["owned_regions"],
            "nonstable partition mismatch")
    require(regions["contribution_mod_2"] is None and data["full_B_parity"] is None,
            "the checkpoint does not determine global parity")
    print(f"{len(known)} individual parities, {len(covered)} stable positions in subtotal "
          f"{subtotal % 2}, open {totals['open_in_sum']}; up to {remaining} nonstable regions remain.")


if __name__ == "__main__":
    main()
