"""Check chapter routing against immutable research trees."""
from collections import Counter
from pathlib import Path
import csv
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
START = "084c682fdabdd61b3dacb44b6bfecb195a22f322"
END = "9cb4492429ef0e7cd4545874d4c7b2ac36c991f2"
DIRS = ("MultiplicationBudget/general-degree", "StructureCompetition")


def sources(rev):
    found = {}
    for d in DIRS:
        raw = subprocess.check_output(["git", "ls-tree", rev + ":" + d], cwd=ROOT)
        for line in raw.decode("utf-8").splitlines():
            meta, name = line.split("\t", 1)
            if name.endswith(".md"):
                mode, kind, blob = meta.split()
                if kind != "blob" or not mode.startswith("100"):
                    raise ValueError(line)
                found[d + "/" + name] = blob
    return found


def check():
    base, current = sources(START), sources(END)
    topics = set(re.findall(r"^\|([\w-]+)\|", (HERE / "INTEGRATION.zh.md").read_text(
        encoding="utf-8"), re.M))
    seen = set()
    used = set()
    totals = Counter()
    with (HERE / "RESEARCH_ROUTES.tsv").open(encoding="utf-8", newline="") as handle:
        reader = csv.reader(handle, delimiter="\t")
        if next(reader) != ["route", "change", "blob", "path"]:
            raise ValueError("unexpected header")
        for code, flag, blob, path in reader:
            kind = "A" if path not in base else "=" if base[path] == blob else "M"
            if path in seen or current.get(path) != blob or flag != kind or code not in topics:
                raise ValueError((code, flag, path))
            used.add(code)
            seen.add(path)
            totals[path.rsplit("/", 1)[0], flag] += 1
    if seen != set(current) or set(base) - seen:
        raise ValueError(("missing source", sorted((current.keys() | base.keys()) - seen)))
    for key, n in sorted(totals.items()):
        print(*key, n)
    print(len(seen), "documents in", len(used), "reading groups")


if __name__ == "__main__":
    check()
