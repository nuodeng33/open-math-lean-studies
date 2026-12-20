"""Checks for ALL-THREE-TILTS.md. Requires pinned ten-line data and SymPy."""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import sympy as sp
from replay_constant import HERE, PIN


def ranks():
    v, y, m, n, p, B, s = sp.symbols("v y m n p B s")
    b = (y - B) / 4
    d = p * v / (y - B)
    G = 1 / (8 * v) - (m * v + d) * (m * v - n + 2 * d) / s
    I = (3 * B - y) / (16 * v) + b * (m * v + d) * (3 * m * v - n + 4 * d) / s
    C = 2 * v * G.diff(v) - G + 2 * B * G.diff(B) + 2 * I.diff(B)
    assert sp.cancel(C.subs({n: 0, p: 0}) + 9 * m**2 * v**2 / (2 * s)) == 0
    # In the open chart rank two gives a two-entry recurrence.
    r = sp.symbols("r")
    a, b, c, d, e = sp.symbols("x7:12")
    M = sp.Matrix([[a, b, c], [b, c + r, d], [c, d, e]])
    assert sp.factor(M.det().coeff(e)) == a * c + a * r - b**2
    assert sp.gcd(M.det().coeff(e), M.det().subs(e, 0)) == 1
    assert sp.gcd(M.det(), b * c - a * d) == 1
    # The condition z_2=0 implies proportional first and third columns.
    assert M.extract([0, 1], [0, 2]).det() == a * d - b * c
    assert sp.gcd(M.det().subs(r, 0), a * d - b * c) == 1
    print("Two rank-two compatibility conditions and the corank bound OK.")


def different_slopes():
    with TemporaryDirectory(prefix="mf25-wh-") as work:
        base = Path(work)
        for name in ("a_ten_lines.py", "a-ten-lines.json"):
            (base / name).write_bytes(
                subprocess.check_output(
                    [
                        "git",
                        "cat-file",
                        "blob",
                        f"{PIN}:MultiplicationBudget/degree32/synthesis/{name}",
                    ],
                    cwd=HERE,
                )
            )
        sys.path.insert(0, work)
        import a_ten_lines as ten

        assert Path(ten.__file__).parent == base
        data = json.loads((base / "a-ten-lines.json").read_text())
        ten.cert(False, data)
        assert len(data[1]["mod"]) == 237
        print("The fixed data give 236 different B values. At most one zero w.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required.")
    ranks()
    different_slopes()
