"""Regression checks for the archived evidence reader. No Lean process is started."""
from __future__ import annotations

import unittest
from unittest.mock import patch

import replay


class TypicalPacket(unittest.TestCase):
    def setUp(self):
        self.base = replay.HERE / "Evidence/Typical"
        self.packet, _, _, _ = replay.read_packet("Typical")

    def check_bad(self, path, corrupted):
        reader = replay.contents

        def read(p):
            return corrupted if p == path else reader(p)

        with patch.object(replay, "contents", read):
            with self.assertRaises(ValueError):
                replay.read_packet("Typical")

    def test_lean_source(self):
        path = replay.source_for("Ch6Upper.TypicalExtra")
        self.check_bad(path, replay.contents(path) + b"\n-- changed\n")

    def test_earlier_chapter_dependency(self):
        path = replay.source_for("StructureCompetition.RealProjection.Coordinates")
        self.check_bad(path, replay.contents(path) + b"\n")

    def test_replay_output(self):
        path = self.base / "Ch6Upper.TypicalExtra.replay.log"
        buf = replay.contents(path).replace(b"CHECKER_EXIT=0", b"CHECKER_EXIT=1")
        self.check_bad(path, buf)

    def test_different_object(self):
        self.packet["objects"]["Ch6Upper.TypicalExtra"]["replayed_object"] = "0" * 64
        original = replay.read

        def read(p):
            return self.packet if p == self.base / "manifest.json" else original(p)

        with patch.object(replay, "read", read):
            with self.assertRaisesRegex(ValueError, "object mismatch"):
                replay.read_packet("Typical")

    def test_axiom_outside_allowlist(self):
        log = replay.contents(self.base / "Inspect.log").decode()
        text = log.replace("propext", "unexpectedAxiom", 1)
        self.assertNotEqual(log, text)
        with self.assertRaises(ValueError):
            replay.validate_audit(text, self.packet["modules"])

    def test_declarations_must_be_complete(self):
        log = replay.contents(self.base / "Inspect.log").decode()
        lines = log.splitlines()
        lines.pop(next(i for i, s in enumerate(lines) if s.startswith("V2THEOREM ")))
        with self.assertRaises(ValueError):
            replay.validate_audit("\n".join(lines), self.packet["modules"])


class VolumePackets(unittest.TestCase):
    def test_scale_scope(self):
        pack, _, _, _ = replay.read_packet("Scales")
        self.assertIn("ChapterSixVolume.centeredRowsBox_fraction", pack["endpoints"])
        self.assertIn("ChapterSixVolume.all_scales_iff_unit", pack["endpoints"])

    def test_joint_consumer(self):
        pack, _, _, _ = replay.read_packet("Joint")
        self.assertIn("ChapterSixVolume.normalized_joint_residual_root", pack["endpoints"])
        self.assertIn("fixed_point_unit_cube", pack["endpoints"])

    def test_sperner_license(self):
        before = replay.contents

        def read(p):
            return b"" if p.name == "LICENSE" else before(p)

        with patch.object(replay, "contents", read):
            with self.assertRaisesRegex(ValueError, "third-party license"):
                replay.read_packet("Joint")

    def test_scale_source_change(self):
        before = replay.contents

        def read(p):
            return before(p) + b"\n" if p.name == "WeightedCoverage.lean" else before(p)

        with patch.object(replay, "contents", read):
            with self.assertRaisesRegex(ValueError, "source closure"):
                replay.read_packet("Scales")


class SievePacket(unittest.TestCase):
    def test_primitive_path_theorem(self):
        pack, _, _, _ = replay.read_packet("Sieve")
        self.assertIn("MF25.SevenFlag.published_seven_sieve", pack["endpoints"])
        self.assertEqual(pack["objects"]["Ch6Upper.SevenFlagPublished"]["origin"], "local")

    def test_archived_digest_change(self):
        before = replay.contents

        def read(p):
            return before(p) + b"\n" if p.suffix == ".receipt" else before(p)

        with patch.object(replay, "contents", read):
            with self.assertRaisesRegex(ValueError, "receipt"):
                replay.read_packet("Sieve")


if __name__ == "__main__":
    unittest.main()
