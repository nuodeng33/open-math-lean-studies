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

def kernel():
    if not os.environ.get("LEAN_PATH"):
        raise SystemExit("Run lake env python replay.py --kernel")
    subprocess.run(["lean", "--version"], check=True)
    with tempfile.TemporaryDirectory() as temp:
        env = dict(os.environ)
        env["LEAN_PATH"] = temp + os.pathsep + env["LEAN_PATH"]
        reports = []
        for module in ("ResidueSign", "Recurrence", "BorderedLimit", "IE28"):
            file = Path(module + ".lean")
            print(hashlib.sha256(file.read_bytes()).hexdigest(), file, flush=True)
            result = subprocess.run(["lean", "--trust=0", "-j1", "-o",
                                     str(Path(temp, module + ".olean")), str(file)],
                                    env=env, stdout=subprocess.PIPE, encoding="utf8")
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            reports.extend(re.findall(r"'(IE28\.[^']+)' depends on axioms: \[([^\]]*)\]", result.stdout))
        if len(set(name for name, _ in reports)) != 8 or any(
                set(ax.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
                for _, ax in reports):
            raise SystemExit("Axiom audit failed")
        print("PASS: eight named results, standard axioms only.")

if __name__ == "__main__":
    if sys.argv[1:] == ["--kernel"]:
        kernel()
    elif not sys.argv[1:]:
        for script in ("derivative_append", "confluent_trace", "residue_recursions", "reciprocal_pencils"):
            subprocess.run([sys.executable, "-B", f"checks/check_{script}.py"], check=True)
    else:
        raise SystemExit("Usage: replay.py [--kernel]")
