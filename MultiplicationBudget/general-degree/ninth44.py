"""Reproduce the compact quartic-face proof for Q^11 + D Q^9 at seven."""

import sys
from pathlib import Path

from quartic_power44 import run

HERE = Path(__file__).resolve().parent

if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--trap"]):
        raise RuntimeError("optional argument --trap (Clang)")
    run(35, HERE / "ninth44.cpp", HERE / "ninth44.txt", bool(sys.argv[1:]))
