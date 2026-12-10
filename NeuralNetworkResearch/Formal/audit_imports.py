"""Print the exact local import graph of the neural Lean project."""

import argparse
from pathlib import Path
import re
import subprocess
import tomllib


IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)$", re.MULTILINE)
FORMAL = "NeuralNetworkResearch/Formal/"


def sources_at(directory, ref):
    if ref is None:
        return {
            p.name: p.read_text(encoding="utf-8-sig")
            for p in sorted(directory.glob("*.lean"))
        }, (directory / "lakefile.toml").read_text(encoding="utf-8-sig")

    def git(*args):
        return subprocess.check_output(["git", "-C", str(directory), *args]).decode("utf-8-sig")

    entries = git("ls-tree", "--full-tree", "-r", "--name-only", ref, "--", FORMAL).splitlines()
    if not entries:
        return {}, ""
    lean = {
        Path(path).name: git("show", f"{ref}:{path}")
        for path in entries
        if path.endswith(".lean") and "/" not in path.removeprefix(FORMAL)
    }
    return lean, git("show", f"{ref}:{FORMAL}lakefile.toml")


def dependency_report(sources, config):
    local = {Path(name).stem: text for name, text in sources.items()}
    owners = {}
    for lib in tomllib.loads(config).get("lean_lib", []):
        for root in lib.get("roots", [lib["name"]]):
            if root in owners:
                raise ValueError(f"Duplicate Lake root: {root}")
            owners[root] = lib["name"]

    graph = {
        module: sorted({
            target for line in IMPORT.findall(text)
            for target in line.split("--", 1)[0].split() if target in local
        })
        for module, text in local.items()
    }
    def closure(module):
        seen = set()
        todo = graph[module].copy()
        while todo:
            dep = todo.pop()
            if dep not in seen:
                seen.add(dep)
                todo.extend(graph[dep])
        return seen

    print(f"{len(local)} files, {len(set(owners.values()))} libraries, "
          f"{sum(map(len, graph.values()))} direct local imports.")
    print()
    print("The arrows point from a module to its direct local imports.")
    print()
    print("| Module | Lake library | Direct imports | Local transitive imports |")
    print("| --- | --- | --- | ---: |")
    for module, deps in sorted(graph.items()):
        target = owners.get(module, "Explicit replay")
        print(f"| {module} | {target} | {', '.join(deps) or '—'} | {len(closure(module))} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", help="Read the committed project at this Git ref")
    options = parser.parse_args()
    dependency_report(*sources_at(Path(__file__).resolve().parent, options.ref))


if __name__ == "__main__":
    main()
