"""Rejection tests for the archived Jacobian proof logs."""
import copy
import unittest
import baseline
import jobs


class Archive(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = jobs.inventory()
        cls.raw = (baseline.PROOFS / "R6.b64").read_bytes()
        cls.rec, cls.logs = baseline.transfer(cls.raw, "6", cls.plan)
        cls.endpoint = cls.plan["cases"]["6"]["target"]

    def reject(self, edit):
        rec, logs = copy.deepcopy(self.rec), dict(self.logs)
        edit(rec, logs)
        with self.assertRaises((ValueError, KeyError)):
            jobs.verify("6", self.plan, rec, logs)

    def test_receipt_scope(self):
        self.assertEqual(len(self.logs), 144)
        self.assertEqual(len(self.rec["replayed"]), 24)
        self.assertEqual(len(baseline.base_table(self.plan, self.rec)), 95)
        self.assertEqual(self.plan["cases"]["6"]["determinant"], 390)

    def test_different_case(self):
        with self.assertRaises(ValueError):
            baseline.transfer(self.raw, "1", self.plan)

    def test_foreign_flags(self):
        self.reject(lambda r, l: r.update(flags=r["legacy"]))

    def test_wrong_row(self):
        self.reject(lambda r, l: r.update(target=jobs.TARGET.format("1")))

    def test_missing_kernel(self):
        self.reject(lambda r, l: l.pop(self.endpoint + ".kernel.log"))

    def test_altered_graph(self):
        self.reject(lambda r, l: r["objects"][self.endpoint].update(imports="0" * 64))

    def test_changed_record(self):
        self.reject(lambda r, l: r["modules"][self.endpoint].__setitem__(0, 0))

    def test_altered_proof(self):
        def edit(r, logs):
            name = self.endpoint + ".kernel.log"
            logs[name] = b"replaying PrintedDense.R6.Order\n"
            r["logs"][name]["sha256"] = jobs.digest(logs[name])
        self.reject(edit)

    def test_wrong_axioms(self):
        def edit(r, logs):
            name = "Inspect.log"
            logs[name] = logs[name].replace(b"propext", b"BadAxiom")
            r["logs"][name]["sha256"] = jobs.digest(logs[name])
        self.reject(edit)

    def test_different_object(self):
        a = baseline.base_table(self.plan, self.rec)
        b = copy.deepcopy(a)
        b[min(b)]["object"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "conflicting import"):
            baseline.same_closure(a, b)


class AllDependencies(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from verify_closure import coverage
        cls.merged = staticmethod(coverage)
        cls.plan, cls.builds = baseline.saved_proofs()
        cls.record = jobs.parse((baseline.PROOFS / "base1.json").read_bytes())

    def test_merged(self):
        self.assertEqual(len(self.merged(self.plan, self.builds, self.record)), 130)

    def test_mismatched_parent(self):
        b = copy.deepcopy(self.builds)
        d = b["6"]["objects"]["MatrixCertificates.Degree30Conclusion"]
        d["object"] = "c" * 64
        with self.assertRaisesRegex(ValueError, "supporting objects"):
            self.merged(self.plan, b, self.record)

    def test_missing_dependency(self):
        r = copy.deepcopy(self.record)
        r["batches"].pop()
        with self.assertRaisesRegex(ValueError, "coverage"):
            self.merged(self.plan, self.builds, r)

    def test_changed_kernel(self):
        r = copy.deepcopy(self.record)
        batch = r["batches"][0]
        batch["log"] += "replaying AnotherModule\\n"
        batch["sha256"] = jobs.digest(batch["log"].encode())
        with self.assertRaisesRegex(ValueError, "transcript"):
            self.merged(self.plan, self.builds, r)

    def test_unverified_active_module(self):
        b = copy.deepcopy(self.builds)
        b["6"]["replayed"].pop()
        with self.assertRaisesRegex(ValueError, "kernel scope"):
            self.merged(self.plan, b, self.record)


if __name__ == "__main__":
    unittest.main()
