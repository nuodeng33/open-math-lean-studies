"""Portable offline tests. Fixtures are synthetic and never written as accepted evidence."""
from copy import deepcopy
import argparse
import json
from pathlib import Path
import tempfile
import unittest

import jobs as j


def fake(text):
    return dict(text=text, exit=0, seconds=1.0, sha256=j.digest(text.encode()))


def fixture(p):
    names = p["order"]
    logs, lines = {}, []
    for m in names:
        lines.append(f"MODULE {m} {len(p['printed'][m])}")
        strict = ""
        for n in p["printed"][m]:
            ax = [] if n.endswith(".top") else ["propext", "Quot.sound"]
            item = dict(module=m, name=n, theorem=True, axioms=ax)
            lines.append("DECL "+j.encoded(item).decode())
            result = ("'"+n+"' depends on axioms: [propext, Quot.sound]" if ax
                      else "'"+n+"' does not depend on any axioms")
            lines.append(result)
            strict += result.replace(", ", ",\n ")+"\n"
        logs[m+".strict.log"] = fake(strict)
        logs[m+".kernel.log"] = fake("replaying "+m+"\n")
    lines.extend("USES "+p["target"]+" "+g for g in p["needed"])
    lines.append("'"+p["target"]+"' depends on axioms: [propext, Quot.sound]")
    logs["Inspect.log"] = fake("\n".join(lines)+"\n")
    return logs


class Inputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs = j.source_input(repo, "177")
        cls.p = cls.inputs[5]
        cls.rec, cls.summary = j.accepted_parent(cls.inputs, registry, j.PIN177)
        cls.logs = fixture(cls.p)

    def test_cases(self):
        self.assertEqual((self.summary["modules"], self.summary["declarations"]), (84, 18999))
        for tag in ("177", "193"):
            src = self.inputs if tag == "177" else j.source_input(repo, tag)
            p, extra = src[5:]
            self.assertEqual(p["order"][-1], "FirstResidue"+tag+"End")
            self.assertEqual(p["imports"][p["order"][-1]], ["FirstResidue"+tag, "NW"+tag+".Final"])
            self.assertEqual(len(src[4]), j.CASES[tag][3])
            self.assertEqual([j.digest(extra[m]) for m in p["order"]], [j.SOURCES[m] for m in p["order"]])
            self.assertIn((p["system"]+".orig.take 11").encode(), j.audit(p))
            self.assertIn((p["ns"]+".orig").encode(), j.audit(p))
            self.assertTrue(all(x.encode() in j.audit(p) for x in p["needed"]))
        if "193" in j.parse((registry/"Index.json").read_bytes())["jobs"]:
            report, info = j.accepted_parent(src, registry)
            self.assertEqual(report["order"][-1], "NW193.Final")
            self.assertEqual(info["original_modules"], 322)

    def test_parent_identity(self):
        raw = (registry/"Evidence/177.b64").read_bytes().strip()
        with self.assertRaises(ValueError):
            j.unpack_parent(self.inputs, raw, "0"*64)
        with self.assertRaises(ValueError):
            j.unpack_parent(self.inputs, raw[:-1], j.PIN177)
        d, old, plan, case, files, p, _ = self.inputs
        for k in ("src", "obj_after", "imports"):
            bad = deepcopy(self.rec)
            bad["objects"][bad["order"][0]][k] = "1"*64
            with self.assertRaises(ValueError):
                d.verify(old, p["tag"], plan, case, files, bad)
        bad = deepcopy(self.rec)
        bad["identity"]["flags"] = ["--trust=1"]
        with self.assertRaises(ValueError):
            d.verify(old, "177", plan, case, files, bad)
        with self.assertRaises(ValueError):
            j.local_sources("193", case, files, old.IMPORT)

    def test_source_drift(self):
        _, old, _, case, files, p, extra = self.inputs
        with tempfile.TemporaryDirectory(dir=scratch) as td:
            tmp = Path(td)
            for m, buf in extra.items():
                (tmp/(m+".lean")).write_bytes(buf)
            end = tmp/(p["order"][-1]+".lean")
            end.write_bytes(end.read_bytes().replace(b"orig.take 11", b"orig.take 10"))
            with self.assertRaises(ValueError):
                j.local_sources("177", case, files, old.IMPORT, tmp)

    def test_declarations(self):
        j.check_logs(self.inputs, self.logs)
        m = self.p["order"][-1]
        source = self.logs["Inspect.log"]["text"]
        link = "USES "+self.p["target"]+" "+self.p["needed"][-1]+"\n"
        for bad in [source.replace(link, ""), source.replace(link, link+link),
                    source.replace("USES ", "BROKEN ", 1), source.replace("propext", "sorryAx", 1),
                    source.replace("propext", "untrusted", 1), source.replace("true", "false", 1),
                    source.replace("MODULE "+m+" 1", "MODULE "+m+" 2"),
                    source.replace("Case177.original_obstruction", "Case193.original_obstruction"),
                    source.replace("Case177.no_direction", "System177.no_direction", 1),
                    source+"warning: leftover\n", source+"unclaimed result\n"]:
            with self.subTest(reason=bad[:70]), self.assertRaises(ValueError):
                j.check_logs(self.inputs, dict(self.logs, **{"Inspect.log": fake(bad)}))
        for suffix in (".kernel.log", ".strict.log"):
            key = m+suffix
            for x in ("", self.logs[key]["text"]*2, "replaying NW177.Final\n"):
                with self.assertRaises(ValueError):
                    j.check_logs(self.inputs, dict(self.logs, **{key: fake(x)}))
            for field, value in (("exit", 1), ("exit", False), ("seconds", -1), ("sha256", "0"*64)):
                broken = deepcopy(self.logs)
                broken[key][field] = value
                with self.assertRaises(ValueError):
                    j.check_logs(self.inputs, broken)

    def test_wrapped_inspection(self):
        source = self.logs["Inspect.log"]["text"]
        def validate(text):
            return j.check_logs(self.inputs, dict(self.logs, **{"Inspect.log": fake(text)}))
        wrapped = source.replace("[propext, Quot.sound]", "[propext,\n Quot.sound]")
        self.assertNotEqual(wrapped, source)
        self.assertEqual(validate(wrapped), validate(source))
        for bad in ["", "Quot.sound]", "  untrusted]", " Quot.sound,\n propext]",
                    " Quot.sound] extra", " MODULE Intruder 0", "  ]", " Quot.sound\n]"]:
            with self.subTest(line=bad), self.assertRaises(ValueError):
                validate(wrapped.replace(" Quot.sound]", bad, 1))
        sample = iter([" Classical.choice,", " Quot.sound]", "NEXT"])
        self.assertEqual(j.inspection_print("'t' depends on axioms: [propext,", sample, "t"),
                         sorted(j.ALLOWED))
        self.assertEqual(next(sample), "NEXT")

    def test_transfer(self):
        raw = (registry/"Evidence/177.b64").read_bytes().strip()
        with tempfile.TemporaryDirectory(dir=scratch) as td:
            target = Path(td)
            for i in range(0, len(raw), j.SLICE):
                (target/f"{i//j.SLICE:03d}.part").write_bytes(raw[i:i+j.SLICE]+b"\n")
            self.assertEqual(j.joined(target), raw)
            (target/"001.part").write_bytes(b"truncated")
            with self.assertRaises(ValueError):
                j.joined(target)
            (target/"001.part").unlink()
            with self.assertRaises(ValueError):
                j.joined(target)

    def test_packet(self):
        for blob in (b'{"a":1,"a":2}', b'{"n":NaN}', b'{ "n": 1 }'):
            with self.assertRaises(ValueError):
                j.unpack(j.packed(blob))
        for blob in (j.packed(b"{}") + b"AAAA", j.packed(b"{}")[:-2]):
            with self.assertRaises(ValueError):
                j.unpack(blob)
        with self.assertRaises(ValueError):
            j.unpack(j.packed(b'{"long":"xxxxxxxxxxxxxxxxxx"}'), 10)

    def test_complete_binding(self):
        # An in-memory shape test. No production save or acceptance path is used.
        p, old = self.p, self.rec
        inventory = {m: {s: row["obj"] for s in j.PARTS} for m, row in old["objects"].items()}
        stamp = j.snapshot(p, old, inventory)
        rows = {}
        for name in p["order"]:
            h = {s: j.digest((name+s+"fixture").encode()) for s in j.PARTS}
            rows[name] = dict(source=j.SOURCES[name], source_after=j.SOURCES[name], files=h.copy(),
                              files_after=h.copy(), imports=j.dependencies(p, old, rows, name))
        report = dict(identity=j.identity(p, old, self.summary), objects=rows,
                      before=deepcopy(stamp), after=deepcopy(stamp), logs=self.logs,
                      inspection=j.check_logs(self.inputs, self.logs))
        def validate(value):
            j.verify(self.inputs, old, self.summary, value, inventory)
        validate(report)
        key = p["order"][-1]
        mutations = [
            lambda r: r["identity"].update(driver="0"*64),
            lambda r: r["identity"].update(flags=["--trust=1"]),
            lambda r: r["before"].update(inventory_sha="0"*64),
            lambda r: r["after"]["direct"].pop(j.SOUND),
            lambda r: r["objects"][key]["imports"].pop(p["final"]),
            lambda r: r["objects"][key].update(source_after="0"*64),
            lambda r: r["objects"][key]["files_after"].pop(".olean.private"),
            lambda r: r["objects"][key]["files"].update({".olean.server": "0"*64}),
            lambda r: r["inspection"]["counts"].pop(key),
            lambda r: r["logs"].pop(key+".kernel.log"),
        ]
        for mutate in mutations:
            bad = deepcopy(report)
            mutate(bad)
            with self.assertRaises(ValueError):
                validate(bad)
        inventory[old["order"][1]][".olean.server"] = "0"*64
        with self.assertRaises(ValueError):
            validate(report)

    def test_read_only_old_directory(self):
        # Tiny synthetic tree for every on-disk checkpoint branch. The real case
        # is authenticated separately in setUpClass, with its full original archive.
        d, old = self.inputs[:2]
        name = "InputFixture.Final"
        names = ["InputFixture.Head", name]
        with tempfile.TemporaryDirectory(dir=scratch) as td:
            root = Path(td).resolve()
            cp = root/"Checkpoints"
            cp.mkdir()
            (root/"InputFixture").mkdir()
            rec = dict(identity={"fixture": True}, objects={}, order=names, cuts={"InputFixture.Head": [2]},
                       logs={}, hashes={}, seconds={}, goals=["Fixture.Claim"])
            (root/"Identity.json").write_bytes(j.json.dumps(rec["identity"], sort_keys=True).encode())
            (cp/"InputFixture.Head.0.end").write_bytes(b"2")
            def log(k, request, output=None):
                value = k+" fixture\n"
                rec["logs"][k] = value
                rec["hashes"][k] = j.digest(value.encode())
                rec["seconds"][k] = 1.0
                (root/k).write_bytes(value.encode())
                obj = dict(request=request, exit=0, seconds=1.0, hash=rec["hashes"][k], output=output)
                (cp/(k+".json")).write_bytes(json.dumps(obj, sort_keys=True).encode())
            for n in names:
                f = root/old.file_for(n)
                f.write_bytes(n.encode())
                for ext in j.PARTS+j.OTHER:
                    f.with_suffix(ext).write_bytes((n+ext).encode())
                row = j.artifacts(root, old.file_for(n))
                deps = {} if n == names[0] else {names[0]: rec["objects"][names[0]]["obj"]}
                rec["objects"][n] = dict(src=j.hashfile(f), obj=row[".olean"], imports=deps)
                log(n+".strict.log", [j.hashfile(f), deps], {s: row[s] for s in j.PARTS})
            objects = [rec["objects"][m]["obj"] for m in names]
            for key, batch, buf in d.audits(old, names, rec["goals"]):
                (root/(key+".lean")).write_bytes(buf)
                log(key+".log", [j.digest(buf), objects])
            log("Kernel0000.log", list(zip(names, objects)))
            (root/"Verified.json").write_bytes(j.encoded(rec))
            (root/"Receipt.b64").write_bytes(b"unit-test-only")
            def inspect():
                return j.inspect_parent_disk(self.inputs, rec, {"receipt": j.digest(b"unit-test-only")}, root)
            def tree():
                return {q: j.hashfile(q) for q in root.rglob("*") if q.is_file()}
            before = tree()
            artifacts = inspect()
            self.assertEqual(before, tree())
            for f in before:
                data = f.read_bytes()
                try:
                    f.write_bytes(data+b"!")
                    if f.name.endswith((".ir", ".ir.sig")):
                        self.assertNotEqual(artifacts, inspect())
                    else:
                        with self.subTest(file=f.name), self.assertRaises(ValueError):
                            inspect()
                finally:
                    f.write_bytes(data)
            (root/"FirstResidue177End.olean").write_bytes(b"shadow")
            with self.assertRaises(ValueError):
                inspect()


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, default=j.HERE.parent.parent)
    ap.add_argument("--receipts", type=Path)
    ap.add_argument("--scratch", type=Path)
    args = ap.parse_args()
    repo = args.repo.resolve()
    registry = (args.receipts or repo/"MonographV2/SplitReceipts").resolve()
    scratch = args.scratch
    unittest.main(argv=["test_jobs.py"], verbosity=2)
