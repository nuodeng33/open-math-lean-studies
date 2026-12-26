"""Offline rejection tests for the historical evidence reader."""
from unittest.mock import patch
import unittest

import replay


class Records(unittest.TestCase):
    def test_changed_baseline(self):
        raw = replay.raw

        def edited(p):
            return raw(p) + (b"\n" if p.name == "MultiplicationNormalizedFactors.lean" else b"")

        with patch.object(replay, "raw", edited), self.assertRaisesRegex(ValueError, "source"):
            replay.sources(1)

    def test_unproven_affine_leaf(self):
        e, data, _ = replay.sources(2)
        data["Ch2AffineStationaryCount"] += b"\n"
        with self.assertRaisesRegex(ValueError, "affine"):
            replay.chapter2(e, data)

    def test_replay_for_different_object(self):
        e, data, _ = replay.sources(7)
        read = replay.read

        def edited(p):
            r = read(p)
            if p.name == "CubicJumpLiteral.kernel.json":
                r["object"] = "0" * 64
            return r

        with patch.object(replay, "read", edited), self.assertRaisesRegex(ValueError, "object"):
            replay.chapter7(e, data)

    def test_wrong_eighth_revision(self):
        e, data, _ = replay.sources(8)
        data["CorrectedChapterEight"] = data["ChapterEight"]
        with self.assertRaisesRegex(ValueError, "CorrectedChapterEight"):
            replay.chapter8(e, data)

    def test_nonattained_substitute(self):
        e, data, _ = replay.sources(9)
        data["AttainedMenu"] = data["FiniteMenus"]
        with self.assertRaisesRegex(ValueError, "source list"):
            replay.chapter9(e, data)

    def test_missing_binary_endpoint(self):
        e, data, _ = replay.sources(9)
        raw = replay.raw

        def edited(p):
            buf = raw(p)
            if p.name == "BinaryMode-axiom-probes.txt":
                return buf.replace(b"BinaryMode.binary_mode", b"BinaryMode.unknown")
            return buf

        with patch.object(replay, "raw", edited), self.assertRaisesRegex(ValueError, "BinaryMode-axiom-probes"):
            replay.chapter9(e, data)

    def test_incomplete_coverage(self):
        read = replay.read

        def edited(p):
            j = read(p)
            if p.name == "sources.json":
                j["roots"] = ["NormalizedDegreeIdentity"]
            return j

        with patch.object(replay, "read", edited), self.assertRaisesRegex(ValueError, "reachability"):
            replay.sources(1)

    def test_unexpected_axiom(self):
        with self.assertRaises(ValueError):
            replay.reports(b"'p' depends on axioms: [Quot.sound,\n outsider]")

    def test_diagnostic(self):
        for bad in (b"Foo.lean:5:2: error: failed", b"warning: unresolved", b"PANIC"):
            with self.subTest(text=bad), self.assertRaises(ValueError):
                replay.reports(bad)


if __name__ == "__main__":
    unittest.main()
