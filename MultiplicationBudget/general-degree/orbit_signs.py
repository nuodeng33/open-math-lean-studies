"""The three outstanding single-axis signs for finite menus."""

from pathlib import Path

from orbit_32 import check as dyadic
from orbit_appell_arb import check as packed

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    signs = {11: 1, 19: -1, 23: -1}
    for name, change in [("orbit-32-seeds.txt", 1), ("orbit-extra-seeds.txt", -1)]:
        seen = []
        for line in (
            Path(__file__).with_name(name).read_text(encoding="ascii").splitlines()
        ):
            j = int(line.split()[1])
            if j in signs:
                assert dyadic(line, signs[j] * change) == j
                assert packed(line, True, signs[j] * change) == j
                seen.append(j)
        assert seen == list(signs)
    print("PASS: both beta signs at drops 11, 19 and 23.")
