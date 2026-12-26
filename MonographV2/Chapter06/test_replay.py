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


if __name__ == "__main__":
    unittest.main()
