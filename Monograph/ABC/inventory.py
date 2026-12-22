"""Index pinned ABC snapshots without checking them out. Python 3.10+, Git."""
import argparse
import collections
import csv
import io
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SYN = "MultiplicationBudget/degree32/synthesis/"
PINS = {
    "early": "5d1e22d24a15cfa5b03854568dc8e5289ecc464f",
    "synthesis": "ebd7f53001554bc0566b20fc881f3adabeaf2797",
    "formal": "ef46547192ec4ab98e44eccaa0b099f2951e1455",
    "research": "084c682fdabdd61b3dacb44b6bfecb195a22f322",
}


def git(*args, stdin=None):
    return subprocess.run(["git", "-C", str(ROOT), *args], input=stdin,
                          check=True, stdout=subprocess.PIPE).stdout


def tree(rev):
    data = git("ls-tree", "-r", "-z", rev)
    result = {}
    for row in data.split(b"\0"):
        if not row:
            continue
        meta, path = row.decode().split("\t", 1)
        if meta.split()[1] == "blob":
            result[path] = meta.split()[2]
    return result


def read_blobs(hashes):
    hashes = sorted(set(hashes))
    raw = io.BytesIO(git("cat-file", "--batch", stdin=("\n".join(hashes)+"\n").encode()))
    output = {}
    for blob in hashes:
        key, kind, n = raw.readline().decode().split()
        if key != blob or kind != "blob":
            raise ValueError(blob)
        output[blob] = raw.read(int(n)).decode("utf-8-sig")
        if raw.read(1) != b"\n":
            raise ValueError("malformed cat-file response")
    return output


def code_lines(text):
    """Strip nested block comments, line comments and strings, keeping line numbers."""
    depth = 0
    string = False
    for line in text.splitlines():
        i, out = 0, []
        while i < len(line):
            c, pair = line[i], line[i:i+2]
            if string:
                if c == '"':
                    string = False
                i += 2 if c == "\\" else 1
            elif pair == "/-":
                depth += 1
                out.append(" ")
                i += 2
            elif depth:
                if pair == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif pair == "--":
                break
            else:
                string = c == '"'
                out.append(" " if string else c)
                i += 1
        yield "".join(out)
    if depth or string:
        raise ValueError("unterminated token")


RISK = re.compile(r"\b(sorry|admit|axiom|axioms|native_decide|sorryAx|ofReduceBool|"
                  r"ofReduceNat|unsafe|implemented_by|extern|run_tac|run_cmd|"
                  r"decide\s*\+\s*native)\b")
DECL = re.compile(r"^(private )?(?:noncomputable )?(theorem|lemma|def|abbrev|structure)"
                  r"\s+([^\s:({\[]+)")


def scan(text):
    imports, decls, prints, flags, stack = [], [], [], [], []
    for no, line in enumerate(code_lines(text), 1):
        line = line.strip()
        if line.startswith("import "):
            imports.extend(line.split()[1:])
        if line.startswith("#print axioms "):
            prints.append(line.split()[2])
            continue
        for hit in RISK.finditer(line):
            flags.append(f"{no}:{hit.group()}")
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("section ") or line in ("section", "noncomputable section"):
            stack.append("")
        elif line == "end" or line.startswith("end "):
            if stack:
                stack.pop()
        m = DECL.match(line)
        if m:
            private, kind, name = m.groups()
            decls.append(dict(line=no, kind=kind, private=bool(private),
                              name=".".join([n for n in stack if n] + [name])))
    return imports, decls, prints, flags


def make():
    trees = {k: tree(v) for k, v in PINS.items()}
    lean = {k: {p: h for p, h in t.items() if p.startswith(SYN) and p.endswith(".lean")}
            for k, t in trees.items()}
    early, current = lean["early"], lean["synthesis"]
    if (len(early), len(current)) != (196, 291) or not early.items() <= current.items():
        raise ValueError("Pinned history changed, stop and inspect paths and blob IDs")
    md = {k: {p: h for p, h in trees[k].items() if p.startswith(SYN) and p.endswith(".md")}
          for k in ("early", "synthesis")}
    blobs = read_blobs(list(current.values())+[h for t in md.values() for h in t.values()])
    by_base = {Path(p).name: p for p in current}
    if len(by_base) != len(current):
        raise ValueError("Ambiguous basename")
    refs = collections.defaultdict(list)
    withdrawn = {}
    for k, t in md.items():
        for p, h in sorted(t.items()):
            lines = blobs[h].splitlines()
            if lines and lines[0].startswith("> **撤回"):
                withdrawn[p] = lines[0]
            for i, line in enumerate(lines, 1):
                for name in sorted(set(re.findall(r"[\w]+\.lean\b", line))):
                    if name in by_base:
                        refs[k, by_base[name]].append(f"{p[len(SYN):]}:{i}")
    records, rows = [], []
    by_hash = {k: collections.defaultdict(list) for k in trees}
    for k, t in trees.items():
        for p, h in sorted(t.items()):
            if p.endswith(".lean"):
                by_hash[k][h].append(p)
    for p, h in sorted(current.items()):
        short = p[len(SYN):]
        imports, decls, prints, flags = scan(blobs[h])
        dep = {}
        for name in imports:
            if name.startswith(("Mathlib", "Lean", "Std", "Init")):
                continue
            path = ("MatrixFormal/" if name.startswith("MatrixCertificates.") else SYN)
            path += name.replace(".", "/") + ".lean"
            dep[name] = dict(path=path, blobs={k: t.get(path) for k, t in trees.items()})
        citations = {k: refs[k, p] for k in md}
        old_exclusions = sorted({s for s in citations["synthesis"]
                                 if SYN+s.rsplit(":", 1)[0] in withdrawn})
        status = "pending"
        if short in ("ReflectionParityAssembly.lean", "ReflectionFreeRows.lean",
                     "ReflectionRank.lean", "ReflectionRankLift.lean"):
            status = "ported-local"
            port = ROOT/"StructureCompetition"/"Lean"/"MonographABC"/short
            if not port.is_file():
                raise ValueError(f"missing migrated module {port}")
            _, target_decls, _, _ = scan(port.read_text(encoding="utf-8"))
            if [d["name"] for d in decls] != [d["name"] for d in target_decls]:
                raise ValueError(f"migration changed declaration inventory in {port}")
        elif old_exclusions:
            status = "audit-retracted-use"
        elif any(name.startswith("MatrixCertificates.") for name in dep):
            status = "port-matrix-first"
        elif dep:
            status = "port-local-import-first"
        elif not citations["synthesis"]:
            status = "locate-prose"
        proof_count = sum(d["kind"] in ("theorem", "lemma") for d in decls)
        records.append(dict(path=p, blob=h, early_blob=early.get(p),
                            identical_in={k: by_hash[k][h] for k in ("formal", "research")},
                            status=status, imports=imports, repo_deps=dep, declarations=decls,
                            print_axioms_source=prints, token_hits=flags,
                            refs=citations, withdrawn_use=old_exclusions))
        rows.append([short, h, early.get(p, "-"), status, proof_count, len(prints),
                     " ".join(imports), " ".join(flags), " ".join(old_exclusions),
                     " ".join(citations["synthesis"]) or "-"])
    summary = dict(commits=PINS, synthesis_lean={k: len(t) for k, t in lean.items()},
                   common_same_path_blob=len(early), added=len(current)-len(early),
                   identical_any_path={k: sum(bool(by_hash[k][h]) for h in current.values())
                                       for k in ("formal", "research")},
                   migration=dict(collections.Counter(rec["status"] for rec in records)),
                   reference_count={k: sum(bool(rec["refs"][k]) for rec in records) for k in md},
                   withdrawal_notices=withdrawn, declaration_kinds=dict(collections.Counter(
                       d["kind"] for rec in records for d in rec["declarations"])),
                   print_directives=sum(len(rec["print_axioms_source"]) for rec in records),
                   token_hits=sum(len(rec["token_hits"]) for rec in records))
    buf = io.StringIO()
    writer = csv.writer(buf, delimiter="\t", lineterminator="\n")
    writer.writerow(["path_in_synthesis", "blob", "early_blob", "queue", "theorems_lemmas",
                     "print_directives", "imports", "token_hits", "withdrawn_use", "refs"])
    writer.writerows(rows)
    return {"inventory.tsv": buf.getvalue(),
            "inventory.jsonl": "".join(json.dumps(r, ensure_ascii=False)+"\n" for r in records),
            "summary.json": json.dumps(summary, ensure_ascii=False, indent=2)+"\n"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="match the checked-in files")
    args = parser.parse_args()
    for name, payload in make().items():
        file = HERE/name
        if args.check:
            if file.read_text(encoding="utf-8") != payload:
                raise SystemExit(f"stale output: {name}")
        else:
            file.write_text(payload, encoding="utf-8", newline="\n")
        print("checked" if args.check else "wrote", name)
