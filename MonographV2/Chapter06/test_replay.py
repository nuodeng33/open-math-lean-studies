"""Corruption tests for the Chapter 6 evidence and integer calculation."""
import re
import unittest
from unittest.mock import patch

import exact
import replay


class Openness(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.e, cls.ledger, cls.independent, cls.order, cls.data = replay.load_open()

    def test_import_order(self):
        with self.assertRaisesRegex(ValueError, "dependency order"):
            replay.closure(list(reversed(self.order)), self.data, ["Sec5All32"])

    def test_report_identity(self):
        data = dict(self.data, Sec5All32=self.data["EndTilt57"])
        with self.assertRaisesRegex(ValueError, "source"):
            replay.receipts(self.e, self.ledger, self.independent, data)

    def test_missing_replay(self):
        original = replay.raw

        def modified(path):
            return b"replaying PackedCert\n" if path.name == "recheck.log" else original(path)

        with patch.object(replay, "raw", modified), self.assertRaisesRegex(ValueError, "kernel roots"):
            replay.receipts(self.e, self.ledger, self.independent, self.data)

    def test_change_degree(self):
        key = "GuardPath17"
        text = self.data[key].replace(b"natDegree = 2}", b"natDegree = 3}", 1)
        with self.assertRaisesRegex(ValueError, "pivot"):
            exact.rank(dict(self.data, GuardPath17=text), "Path17")

    def test_flip_inverse_digit(self):
        def flip(m):
            return hex(int(m[0], 16) ^ 1).encode()

        text = re.sub(rb"0x[0-9a-f]+", flip, self.data["CertPath23"], count=1)
        with self.assertRaisesRegex(ValueError, "integer identity"):
            exact.rank(dict(self.data, CertPath23=text), "Path23")

    def test_bad_majorant(self):
        text = re.sub(rb"def width : .* := \d+", "def width : ℕ := 3".encode(),
                      self.data["CertTilt55"], count=1)
        with self.assertRaisesRegex(ValueError, "carry bound"):
            exact.rank(dict(self.data, CertTilt55=text), "Tilt55")

    def test_unrecognized_term(self):
        text = self.data["RankPath17"].replace(b"Term.x +", b"Term.x /", 1)
        with self.assertRaisesRegex(ValueError, "operator"):
            exact.arithmetic(text.decode())

class Histories(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        earlier = replay.load_open()[-1]
        cls.data, _ = replay.eight_sources(earlier)
        cls.e = replay.EIGHT / "Evidence"

    def test_earlier_matrix_list(self):
        wrong = dict(self.data, FinalSieve=self.data["Table56Sieve"])
        with self.assertRaisesRegex(ValueError, "FinalSieve"):
            replay.roster(wrong, self.e)

    def test_row_mapping(self):
        raw = replay.raw

        def tamper(f):
            b = raw(f)
            return b.replace(b"SieveRow021", b"SieveRow022") if f.suffix == ".batch-covered" else b

        with patch.object(replay, "raw", tamper), self.assertRaisesRegex(ValueError, "batch-covered"):
            replay.roster(self.data, self.e)

    def test_unchecked_table(self):
        wrong = dict(self.data, UnlistedWord=self.data["OriginalDensity"])
        with self.assertRaisesRegex(ValueError, "UnlistedWord"):
            replay.flag_evidence(wrong, self.e)

    def test_old_inverse(self):
        wrong = dict(self.data, ReverseFullConstrained17=self.data["ReverseFullConstrained18"])
        with self.assertRaisesRegex(ValueError, "ReverseFullConstrained17"):
            replay.reverse_evidence(wrong, self.e)

    def test_failed_computation(self):
        raw = replay.raw

        def fail(p):
            return b"1\\n" if p.name == "ReverseComplete30.exit" else raw(p)

        with patch.object(replay, "raw", fail), self.assertRaisesRegex(ValueError, "ReverseComplete30 exit"):
            replay.reverse_evidence(self.data, self.e)



class AssembledHistories(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import histories as h
        cls.reader = h
        cls.pack = h.ed.read(h.BASE / "manifest.json")
        cls.sources = {m: h.raw(h.source(m)) for m in cls.pack["sources"] if m not in cls.pack["shared"]}

    def test_shape_and_coordinates(self):
        names = self.pack["endpoints"]
        for name in ("EightFlags.literal_profile", "PhysicalWord.representation_clean",
                     "PhysicalWord.word_lifts_canonical", "FlagFiber.thirty_two_finite"):
            self.assertIn("MF25.ChapterSix." + name, names)

    def test_exact_named_histories(self):
        names = self.pack["endpoints"]
        for label in ("PhysicalWord.canonical_target_iff", "PhysicalWord.has_name",
                      "PhysicalWord.in_table", "PhysicalWord.density_iff_original_canonical_charts",
                      "UpperComplete.original_minus_32", "Table56.all_actual_generic_eight_programs"):
            self.assertIn("MF25.ChapterSix." + label, names)
        self.assertIn("DoubleChartKernel", self.pack["blocks"]["Hist56.Declared"]["direct"])

    def test_original_chart_digest(self):
        altered = dict(self.sources)
        altered["DeclaredCharts"] += b"\n"
        with self.assertRaises(ValueError):
            self.reader.assemble(self.pack, altered)

    def test_actual_chart_replay(self):
        h = self.reader
        modules = dict(self.pack["blocks"])
        name = "Hist56.Canonical"
        modules[name] = dict(modules[name], object="0"*64)
        with self.assertRaisesRegex(ValueError, "replay object"):
            h.verify_replay(name, modules, h.BASE / "Evidence")

    def test_changed_body(self):
        edited = dict(self.sources)
        original = edited["ShapeOf32"]
        edited["ShapeOf32"] = original.replace(b" = 23", b" = 22", 1)
        self.assertNotEqual(edited["ShapeOf32"], original)
        with self.assertRaisesRegex(ValueError, "assembled source"):
            self.reader.assemble(self.pack, edited)

    def test_unpaired_block(self):
        plan = dict(self.pack)
        plan["order"] = self.pack["order"][1:]
        with self.assertRaisesRegex(ValueError, "block set"):
            self.reader.assemble(plan, self.sources)

    def test_swapped_operand_import(self):
        edited = dict(self.sources)
        edited["CanonicalZeroRows"] = b"import AnotherLibrary\n" + edited["CanonicalZeroRows"]
        with self.assertRaisesRegex(ValueError, "ordered imports"):
            self.reader.assemble(self.pack, edited)

    def test_altered_olean(self):
        h = self.reader
        modules = dict(self.pack["blocks"])
        name = "Hist56.CanonicalSlots"
        modules[name] = dict(modules[name], replayed="1" * 64)
        with self.assertRaisesRegex(ValueError, "replay object"):
            h.verify_replay(name, modules, h.BASE / "Evidence")

    def test_different_peer(self):
        h = self.reader
        modules = dict(self.pack["blocks"])
        name = next(k for k, v in modules.items() if len(v["targets"]) > 1)
        other = next(m for m in modules[name]["targets"] if m != name)
        modules[other] = dict(modules[other], targets=[other])
        with self.assertRaisesRegex(ValueError, "replay group"):
            h.verify_replay(name, modules, h.BASE / "Evidence")


if __name__ == "__main__":
    unittest.main()
