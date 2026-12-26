"""Prepare the pinned TR-06 dependency. No working tree or Git modification outside deps/."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import hashlib
import json
from pathlib import Path
import re
import time
from urllib.request import urlopen

BASE = Path(__file__).resolve().parent
REV = "948b4acd40fdc5ff849adb5a64266d2e43eb4f77"
URL = "https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/" + REV + "/lean-statements/"
CHECK_LINES = re.compile(
    r'^(?:import LeanCert\.Tactic\.Verification|set_option leancert\.trust "#?kernel"|'
    r'#assert_trust kernel .+|#print axioms .+)$', re.M)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def download(name):
    for attempt in range(4):
        try:
            with urlopen(URL + name, timeout=50) as response:
                return response.read()
        except OSError:
            if attempt == 3:
                raise
            time.sleep(2 ** attempt)


def prepare(item, source):
    name, (before, after, edits) = item
    if re.fullmatch(r'NLA/(Proofs/TR06|TR06|Statements)/[a-zA-Z0-9_]+\.lean', name) is None:
        raise ValueError(name)
    dst = BASE / "deps" / name
    if dst.exists() and digest(dst.read_bytes()) == after:
        return False
    data = (source / name).read_bytes() if source else download(name)
    if digest(data) != before:
        raise ValueError("Upstream source hash mismatch for " + name)
    lines = CHECK_LINES.sub("", data.decode("utf-8").replace("\r\n", "\n")).splitlines(True)
    for start, end, replacement in reversed(edits):
        lines[start:end] = [replacement]
    data = "".join(lines).encode()
    if digest(data) != after:
        raise ValueError("Lean 4.37.1 compatibility hash mismatch for " + name)
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(data)
    return True


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, help="Optional local upstream lean-statements/ at the pinned revision")
    p.add_argument("--jobs", type=int, default=4)
    args = p.parse_args()
    files = json.loads((BASE / "tr06.lock.json").read_text(encoding="utf-8"))
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        wrote = sum(pool.map(lambda x: prepare(x, args.source), files.items()))
    print(f"TR-06 {REV} | {len(files)} sources verified | {wrote} prepared")
