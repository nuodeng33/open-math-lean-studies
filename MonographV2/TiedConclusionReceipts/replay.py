"""Read back the two parent proofs and the independent Linux replay of the union."""
from __future__ import annotations
import json
import math
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "TiedConclusion"))
import join as j

need, sha, cc = j.require, j.digest, j.cc
STAGE = "fdf235ae38527553dde77ebfcf6716e63d9e7e956569073aee7ede869f0dcaf1"
REDUCTION = "89337982be2eaa648c7e4ba1f1b2167923947a39fe38f694f4189d7d03dc30a0"


def packet():
    idx = cc.chapter.normalized(HERE / "Index.json")
    need(sha(idx) == STAGE, "index")
    meta = json.loads(idx)
    output = []
    for file in ("Reduction.json", "Endpoint.json", "Kernel.json", "Complete.json"):
        b = (HERE / file).read_bytes()
        need(sha(b) == meta["files"][file], "report " + file)
        if file == "Reduction.json":
            need(sha(b) == REDUCTION, "original two-chart cache")
        obj = json.loads(b)
        need(b == cc.canon(obj), "noncanonical " + file)
        output.append(obj)
    return meta, *output


def checked(record, command):
    need(set(record) == {"command", "exit", "output", "seconds"}, "command fields")
    need(record["command"] == command and type(record["exit"]) is int
         and record["exit"] == 0, "command or status")
    need(type(record["seconds"]) in (int, float) and math.isfinite(record["seconds"])
         and record["seconds"] >= 0, "recorded time")
    j.stock.clean(record["output"], str(command))
    return record["output"]


def verify(info, refs, e, runs, end, inputs):
    pins, sources, graph, _, settings, aa, bb, version, order, raw = inputs
    known = {**aa, **bb}
    identity = dict(lean=version, compiler=j.LEAN, pins=pins, flags=cc.FLAGS)
    need(e["identity"] == refs["environment"] == identity and e["checker"] == j.CHECKER,
         "compiler, checker or pins")
    need(e["revision"] == info["revision"] and e["run"] == str(info["workflow_run"]), "run")
    need(refs["revision"] == "1fa9c6c6c7639fe4263ace697b21180601fe7746" and not refs["failed"] and not refs["blocked"],
         "reduction inputs")
    need(e["reduction"] == refs["results"][j.REDUCTION] == j.PIN, "closure fingerprint")
    need(e["receipt_hashes"] == list(j.CHECKED.values()), "parent receipts")
    input_map = {n: d["source"] for n, d in known.items()}
    input_map.update({n: sha(sources[n]) for n in order})
    input_map[j.FINAL] = sha(raw)
    need(e["sources"] == input_map and set(input_map) == set(e["products"])
         and len(input_map) == 2295, "input coverage")
    for n, files in e["products"].items():
        need(".olean" in files and set(files).issubset(cc.FILETYPES)
             and all(re.fullmatch("[0-9a-f]{64}", v) for v in files.values()), n + " outputs")
        if n in known:
            need(files == known[n]["parts"], n + " parent output")
    changed, rebuilt = set(), {j.FINAL}
    for n in order:
        goal = dict(input=sha(sources[n]), environment=sha(cc.canon(identity)),
                    imports={k: refs["results"][k] for k in graph[n]})
        if settings[n] != cc.FLAGS:
            goal["legacy_flags"] = settings[n]
        if n not in known and changed.intersection(graph[n]):
            rebuilt.add(n)
        if sha(cc.canon([goal, e["products"][n]])) != refs["results"][n]:
            need(n in known or n in rebuilt, n + " unexplained product change")
            changed.add(n)
    need(e["changed"] == sorted(changed) and rebuilt == set(e["builds"]), "strict rebuild coverage")
    for n in rebuilt:
        path = j.ch.file_for(n)
        cmd = [*settings.get(n, cc.FLAGS), "-o", path.with_suffix(".olean").as_posix(), path.as_posix()]
        output = checked(e["builds"][n], cmd)
        if n == j.FINAL:
            need(j.stock.axioms(output, j.GOALS) == e["claims"], "strict conclusions")
    j.stock.check_kernel(checked(e["kernel"], ["-v", j.FINAL]), [j.FINAL])
    probe = j.stock.inspection([j.FINAL], j.GOALS).removeprefix(b"module\n").replace(b"import all ", b"import ")
    need(sha(probe) == e["probe"], "audit source")
    log = checked(e["audit"], [*cc.FLAGS, "AuditTiedConclusion.lean"])
    rows, claims = j.stock.read_audit(log.strip(), [j.FINAL], j.GOALS)
    need(rows == e["counts"] and rows[j.FINAL][1] >= 2 and claims == e["claims"], "audit")
    covered = []
    for record in runs:
        names = record["command"][1:]
        need(1 <= len(names) <= 24 and len(set(names)) == len(names), "kernel batch")
        j.stock.check_kernel(checked(record, ["-v", *names]), names)
        covered.extend(names)
    need(covered == [n for n in order if n not in known], "independent replay coverage")
    need(end == dict(endpoint=sha(cc.canon(e)), replay=sha(cc.canon(runs)), modules=len(input_map),
                     checked=len(covered)+1), "completion summary")
    return end, e["claims"]


if __name__ == "__main__":
    print("Verified tied point", verify(*packet(), j.inputs()))
