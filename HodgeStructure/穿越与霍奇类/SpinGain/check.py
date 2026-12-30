"""Run all SpinGain arithmetic checks with Python 3.10+ and no dependencies."""
import runpy
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O.")

if __name__ == "__main__":
    for name in ("grow8_all_terms.py", "two-rows-exact-filter.py",
                 "grow8power-cert.py", "two-rows-doubled-cert.py", "slot-axes.py", "independent.py"):
        runpy.run_path(str(Path(__file__).with_name(name)), run_name="__main__")
