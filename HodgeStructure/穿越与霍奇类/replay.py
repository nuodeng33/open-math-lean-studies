"""Replay the portable finite calculations. Python 3.10+, standard library."""
from pathlib import Path
import sys, hashlib, subprocess
here=Path(__file__).resolve().parent
for src in sorted(here.glob("verify_*.py")):
    args=["--full"] if src.name=="verify_intervals.py" else []
    print("$ python -B",src.name,*args,flush=True)
    print("sha256",hashlib.sha256(src.read_bytes()).hexdigest(),flush=True)
    p=subprocess.run([sys.executable,"-X","utf8","-B",src.name,*args],cwd=here,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf8")
    print(p.stdout.rstrip(),flush=True)
    print("Exit",p.returncode,flush=True)
    p.check_returncode()
