"""Regression checks for Nine. Run normally, or with --tsv for the sparse z table.

The check reads Lean literal tables only. It does not compile Lean or prove
that the geometric construction realizes these coefficients.
"""
import argparse
import contextlib
import re
import sys
from pathlib import Path

import independent as ref

NINE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(NINE.parent))


def signed_columns(matrix):
    columns = []
    for col in ref.tr(matrix):
        hits = [(j, x) for j, x in enumerate(col) if x != 0]
        assert len(hits) == 1 and abs(hits[0][1]) == 1
        columns.extend(hits)
    return columns


def check_lean_tables(degrees):
    # Intentionally fail if these literal declarations are refactored.
    src = (NINE / "NineSpin.lean").read_text(encoding="utf-8")
    gamma, tail = src.split("def gamma :", 1)[1].split("def complexUnit :", 1)
    unit = tail.split("def chirality :", 1)[0]

    def columns(s):
        return [(int(i), int(v)) for i, v in
                re.findall(r"\(\s*(\d+)\s*,\s*(-?\d+)\s*\)", s)]

    j, *forms = ref.matrices()
    assert columns(unit) == signed_columns(j), "complexUnit columns differ"
    generators = [ref.neg(ref.mul(p, j)) for p in forms]
    assert columns(gamma) == [col for g in generators for col in signed_columns(g)], \
        "gamma columns differ"
    table = (NINE / "NineData.lean").read_text(encoding="utf-8")
    body = table.split("def charges :", 1)[1].split("theorem posL", 1)[0]
    rows = re.findall(r"!\[([-\d,\s]+)\]", body)
    assert [[int(x) for x in r.split(",")] for r in rows] == degrees, "charges differ"
    print("Lean literal tables match: 64 charges, 256 gamma columns, 32 complexUnit columns.")


def compare():
    ref.verify_rows()
    degrees, z = ref.fourier(ref.wit())
    ref.closures(degrees)
    ref.spin(z)
    ref.fullcheck()
    check_lean_tables(degrees)

    # Compare two different constructions of the same exterior four-form.
    import nine_spin as original
    z0 = {tuple(original.xi(mask)): v for mask, v in original.Z.items()
          if mask.bit_count() == 4 and v}
    assert z == z0, "four-form mismatch"
    print("Both algorithms agree on all 512 terms including signs and normalization.")
    keys = ((20, 21, 22, 23), (8, 9, 22, 23), (9, 11, 21, 23), (9, 10, 21, 22))
    coords = tuple(z.get(k, 0) for k in keys)
    assert coords == (-33792, 0, 0, 0)
    print("nonzeroProbe input (v, a, b, c):", coords)
    return z


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tsv", action="store_true",
                        help="write the sorted nonzero coefficients to stdout")
    args = parser.parse_args()
    if not args.tsv:
        compare()
        return
    with contextlib.redirect_stdout(sys.stderr):
        z = compare()
    print("i", "j", "k", "l", "coefficient", sep="\t")
    for key, value in sorted(z.items()):
        print(*key, value, sep="\t")


if __name__ == "__main__":
    main()
