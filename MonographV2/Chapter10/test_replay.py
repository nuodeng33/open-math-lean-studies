"""Reject invalid manifests, invalid proof dependencies and mixed MF-01 releases."""
import json
import unittest
import replay as audit


class EvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.four = audit.load("FOUR")
        cls.general = audit.load("GENERAL")

    def test_manifest_names(self):
        for bad in ["../a", "/a", "c:/a", r"dir\file"]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                audit.manifest(("f" * 64 + "  " + bad).encode())

    def test_repeated_manifest_record(self):
        with self.assertRaises(ValueError):
            audit.manifest(("f" * 64 + "  a\n").encode() * 2)

    def test_mixed_sources(self):
        for m in ["Additional", "ErrorConsumer"]:
            buf = dict(self.four)
            buf["src/" + m + ".lean"] = self.general[m + ".lean"]
            with self.subTest(m=m), self.assertRaises(ValueError):
                audit.four(buf)

    def test_foreign_axiom(self):
        with self.assertRaises(ValueError):
            audit.check_log(b"'f' depends on axioms: [propext, bad]")

    def test_missing_import(self):
        with self.assertRaises(ValueError):
            audit.proof_graph({"a.lean": b"import Missing\n"}, ["a"], "", {"a"})

    def test_mixed_receipts(self):
        name = "independent-receipts/replay-result.json"
        receipt = json.loads(self.general[name])
        for item in receipt["receipts"]:
            if item["module"] == "RawCompiler":
                item["new_object_sha256"] = audit.four(self.four)["RawCompiler"][1]
        buf = {**self.general, name: json.dumps(receipt).encode()}
        with self.assertRaisesRegex(ValueError, "RawCompiler object"):
            audit.general(buf)

    def test_failed_module(self):
        name = "independent-receipts/replay-result.json"
        receipt = json.loads(self.general[name])
        receipt["receipts"][0]["exit"] = 1
        with self.assertRaises(ValueError):
            audit.general({**self.general, name: json.dumps(receipt).encode()})


if __name__ == "__main__":
    unittest.main()
