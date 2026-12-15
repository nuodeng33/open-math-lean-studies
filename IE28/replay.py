"""Exact arithmetic or a fresh Lean replay. See README.md."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile

base = Path(__file__).resolve().parent
os.chdir(base)

# Require each released result exactly once, in the expected module.
AUDIT = {
    "ResidueSign": ("scaledMark_bounds", "scaledMark_neg"),
    "Recurrence": ("recurrence_mark_eq", "recurrence_mark_neg"),
    "BorderedLimit": ("eventually_bordered_identity_fails", "no_bordered_family",
                      "two_scale_exclusion"),
    "IE28": ("quadrant_root",),
}

def audit(module, output):
    reports = re.findall(r"'(IE28\.[^']+)' depends on axioms: \[([^\]]*)\]", output)
    expected = sorted("IE28." + name for name in AUDIT[module])
    actual = sorted(name for name, _ in reports)
    if actual != expected:
        raise SystemExit(f"{module}: expected {expected}, got {actual}")
    for name, axioms in reports:
        extra = set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
        if extra:
            raise SystemExit(f"{name}: unexpected axioms {sorted(extra)}")

def kernel():
    if not os.environ.get("LEAN_PATH"):
        raise SystemExit("Run lake env python replay.py --kernel")
    subprocess.run(["lean", "--version"], check=True)
    with tempfile.TemporaryDirectory() as temp:
        env = dict(os.environ)
        env["LEAN_PATH"] = temp + os.pathsep + env["LEAN_PATH"]
        for module in AUDIT:
            file = Path(module + ".lean")
            print(hashlib.sha256(file.read_bytes()).hexdigest(), file, flush=True)
            result = subprocess.run(["lean", "--trust=0", "-j1", "-o",
                                     str(Path(temp, module + ".olean")), str(file)],
                                    env=env, stdout=subprocess.PIPE, encoding="utf8")
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            audit(module, result.stdout)
        print("PASS: eight named results, standard axioms only.")

if __name__ == "__main__":
    if sys.argv[1:] == ["--kernel"]:
        kernel()
    elif not sys.argv[1:]:
        for script in ("derivative_append", "confluent_trace", "residue_recursions", "reciprocal_pencils"):
            subprocess.run([sys.executable, "-B", f"checks/check_{script}.py"], check=True)
    else:
        raise SystemExit("Usage: replay.py [--kernel]")
