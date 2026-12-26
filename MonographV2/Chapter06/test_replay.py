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


if __name__ == "__main__":
    unittest.main()
