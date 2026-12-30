"""Run the finite arithmetic checks for the spin moment identities."""
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Run without -O.")

if __name__ == "__main__":
    for name in ("extreme_check.py", "active_transfer.py", "active_gram.py",
                 "slot-covariance.py", "dual_moment.py", "finite_slope.py", "finite_angles.py", "second_cert.py", "sym_cert.py",
                 "aux_table.py", "cross_aux.py", "cross_reuse.py"):
        runpy.run_path(str(Path(__file__).with_name(name)), run_name="__main__")
