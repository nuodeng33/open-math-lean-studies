"""Check exact-name invocations of the official LeanChecker replay function."""
import hashlib
import json

GRAPH = "7f1e7d53cd929f151a7f49ea103884f943fa9bf95dfb46bba1bda4f7c71c1372"
SERIES = "3375f089aa5bb53147b3b254486a0e07ddfd42040f5517e25f3dc0b875fc7698"
DRIVER = "75211b0b77a953167cb25da51c23599995954ba08a9ffceee1fc7d10fe7e6a70"
OFFICIAL = "76ce36adce4033272a401fc6e316826b2ae1d7e48ea0d6213e85acf07b316118"
SOURCE = "9c4b1e34256f40b0f85a3a69aa21c8ebe797d46945805e073ded7576db51e25b"
CLI = {"Ch4.Filling", "Ch4.FillingCoverage", "Ch4.RelativeSection", "Prop47OriginalConclusion",
       "Prop47OriginalUnframedNoFill", "Prop47OriginalFramedNoFill", "Prop47NativeStiefelHomology"}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def verify_exact(here, pack):
    meta = pack["kernel_methods"]
    require(meta["source"] == SOURCE and meta["official"] == OFFICIAL, "LeanChecker identity")
    raw = (here / "Evidence" / "ExactReplay.lean").read_bytes().replace(b"\r\n", b"\n")
    require(meta["driver"] == digest(raw) == DRIVER, "exact-name driver")
    methods = meta["methods"]
    series = meta["series"]
    graph = meta.get("graphs", {})
    if graph:
        driver = (here / "Evidence" / "PrivateReplay.lean").read_bytes().replace(b"\r\n", b"\n")
        require(meta["graph_driver"] == digest(driver) == GRAPH, "graph driver")
    require(set(graph) == {k for k, v in methods.items() if v == "graph"}, "graph target ledger")
    if series:
        driver = (here / "Evidence" / "ExactReplayGroup.lean").read_bytes().replace(b"\r\n", b"\n")
        require(meta["series_driver"] == digest(driver) == SERIES, "series driver")
    require(set(series) == {k for k, v in methods.items() if v == "series"}, "sequential target ledger")
    logs = {m: r["replay"] for m, r in pack["local_replays"].items()}
    for k, item in pack["audits"].items():
        logs["Ch4Audit." + k] = item["kernel"]
    for k, item in pack.get("shared_rechecks", {}).get("replays", {}).items():
        logs[k] = item["replay"]
    require(set(methods) == set(logs), "kernel method coverage")
    for m, method in methods.items():
        require(method in {"cli", "exact", "series", "graph"}, m)
        if m in CLI:
            require(method == "cli", f"{m} endpoint checker")
        if method in {"exact", "series", "graph"}:
            log = logs[m]
            require(log["exit"] == 0, f"{m} return status")
            content = (here / "Evidence" / log["file"]).read_bytes().replace(b"\r\n", b"\n")
            require(digest(content) == log["sha256"], f"{m} replay identity")
            names = [m]
            if method == "graph":
                names = graph[m]
                require(2 <= len(names) <= 64 and len(names) == len(set(names)), f"{m} graph target count")
                if m in pack["local_replays"]:
                    require(m in names and all(logs[k] == log and graph[k] == names for k in names),
                            f"{m} graph membership")
                else:
                    require(names == pack["shared_rechecks"]["replays"][m]["group"], f"{m} graph sequence")
                pending = set(names)
                external = set()
                for n in names:
                    deps = set(pack["sources"][n]["imports"])
                    require(not pending.intersection(deps), f"{m} graph order")
                    external.update(deps.difference(names))
                    pending.remove(n)
                visited = set()
                while external:
                    d = external.pop()
                    if d in visited:
                        continue
                    require(d not in names, f"{m} imported target")
                    visited.add(d)
                    external.update(pack["sources"][d]["imports"])
            if method == "series":
                names = series[m]
                require(2 <= len(names) <= 4 and len(names) == len(set(names)), f"{m} sequence length")
                if m in pack["local_replays"]:
                    require(m in names and all(logs[k] == log and series[k] == names for k in names),
                            f"{m} common replay transcript")
                else:
                    require(names == pack["shared_rechecks"]["replays"][m]["group"], f"{m} shared sequence")
            require(content.decode("utf8").splitlines() == ["replaying " + n for n in names], f"{m} exact membership")
    require(meta["methods_sha256"] == digest(json.dumps(methods, sort_keys=True).encode()), "method list")
    for m, r in meta["comparison"].items():
        require(methods[m] == "cli" and r["exit"] == 0, f"{m} comparison")
        trial = (here / "Evidence" / (m + ".comparison.txt")).read_bytes().replace(b"\r\n", b"\n")
        require(r["sha256"] == digest(trial) == logs[m]["sha256"], f"{m} comparison hash")
        require(trial.decode("utf8").splitlines() == ["replaying " + m], f"{m} comparison target")
    require(set(meta["comparison"]) == {"Ch4.Primitive", "Ch4.ExactSingular"}, "comparison membership")
