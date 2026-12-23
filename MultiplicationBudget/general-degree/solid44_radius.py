"""Rational checks of the error margins in PURE-CENTER-44.

Run after verifying the complete five-face transcript in this directory.
This calculation checks the numerical inequalities only.
"""

import ast
import re
from fractions import Fraction as Q
from pathlib import Path


def main():
    home = Path(__file__).resolve().parent
    W = 2**96
    rows = (home / "pure-center44.txt").read_text(encoding="ascii").splitlines()
    assert len(rows) == 15039
    scales = [int(line.split(maxsplit=5)[4]) for line in rows]
    print("scale numerators", min(scales), max(scales))
    assert min(scales) > 0 and max(scales) <= 48
    log = (home / "solid44-replay.txt").read_text(encoding="ascii")
    assert "closed face partitions passed 15039" in log
    matches = re.findall(
        r"^face (\d) rows (\d+) steps .* rounded up (\d+) guard margins [^\[]+(\[.*\])$",
        log,
        re.MULTILINE,
    )
    assert len(matches) == 5
    upper = Q(max(int(t[2]) for t in matches), 10**9)
    minimum = min(Q(z, W) for t in matches for z in ast.literal_eval(t[3]))
    print("ratio bound", upper, "least guard in grid units", minimum * W)
    assert upper <= Q(999945007, 10**9)
    assert minimum > Q(1, 10**6)
    assert Q(7500000000, W) > Q(1, 2**64)
    err = Q(1, 2**184)
    ell = Q(1, 2**56)
    assert err / 4 < ell * Q(1, 3 * 2**128)
    assert err / 4 < minimum**2 * Q(77, 9)
    assert 36 * 2**30 * err * 2**64 < Q(1, 2**84)
    assert upper * (1 + ell) ** 4 + Q(1, 2**84) < 1
    eta = Q(1, 2**288)
    tau = Q(27, 8)
    assert 1 + 9 * 25 + 27 * 5 + 81 < 5**4
    assert sum(tau ** (44 - j) * 5**j for j in range(43)) < 2 * 5**44
    assert (25 * tau**2 + 5 * tau**3) / 11 < 48
    assert 2 * eta * 5**44 + (1 + 48 * eta) ** 11 - 1 < err
    print("Final ordinary radius 2^(-288)")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
