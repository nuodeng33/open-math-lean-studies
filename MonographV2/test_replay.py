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


class PlanarResults(unittest.TestCase):
    def test_genuine_angular_and_component_endpoints(self):
        p, _, _, _ = replay.read_packet("Planar")
        self.assertEqual(set(p["objects"]), {"JetWords.Angles", "JetWords.Touch"})
        self.assertEqual(set(p["endpoints"]), {
            "JetWords.Planar.slope_radius", "JetWords.Planar.augmented_radius",
            "JetWords.Gap.overlap_iff", "JetWords.Gap.no_overlap_iff_closed_component",
            "JetWords.Gap.no_overlap_iff_same_component",
            "JetWords.Gap.strip_miss_iff_component", "JetWords.Gap.endpoints_insufficient",
        })

    def test_changed_scope(self):
        p, _, _, _ = replay.read_packet("Planar")
        p["roots"] = ["JetWords.Angles"]
        original = replay.read

        def read(path):
            if path == replay.HERE / "Evidence/Planar/manifest.json":
                return p
            return original(path)

        with patch.object(replay, "read", read):
            with self.assertRaisesRegex(ValueError, "source closure"):
                replay.read_packet("Planar")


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


class UpperAndVolume(unittest.TestCase):
    def test_upper_scope(self):
        data = replay.read_packet("Upper")[0]
        for endpoint in (
            "MF25.LocalConvexity.Circuits.inputs_iff_window",
            "MF25.LocalConvexity.Circuits.first_actual",
            "Ch6Upper.density_budgets_29_30_31",
            "Ch6Upper.TypicalCost.published_extra_product",
        ):
            self.assertIn(endpoint, data["endpoints"])

    def test_six_probability(self):
        data = replay.read_packet("SixProbability")[0]
        for name in ("sixOriginalGood_volume", "sixOriginalCovered_volume_of_chart"):
            self.assertIn("ChapterSixVolume." + name, data["endpoints"])

    def test_grid_kernels(self):
        data = replay.read_packet("Grid")[0]
        self.assertIn("ChapterSixVolume.finalUncovered_strict", data["endpoints"])
        for k in range(1, 25):
            rows = data["objects"][f"VolumeGrid.Row{k:02}"]
            slices = data["objects"][f"VolumeGrid.Slice{k:02}"]
            self.assertEqual(rows["replay"], slices["replay"])

    def test_unpaired_grid_logs(self):
        before = replay.read
        data = replay.read_packet("Grid")[0]
        data["objects"]["VolumeGrid.Slice07"]["replay"] = data["objects"]["VolumeGrid.Slice06"]["replay"]

        def swapped(p):
            return data if p == replay.HERE / "Evidence/Grid/manifest.json" else before(p)

        with patch.object(replay, "read", swapped):
            with self.assertRaisesRegex(ValueError, "grid log pairing|Slice07 replay"):
                replay.read_packet("Grid")


class ClassificationPacket(unittest.TestCase):
    def test_cross_chapter_theorems(self):
        data = replay.read_packet("Classification")[0]
        ns = "MF25.LocalConvexity.Circuits."
        for name in ("boundary_eight_actual", "actual_inputs", "actual_indicator",
                     "actual_degrees", "second_actual", "triples_actual", "density_windows"):
            self.assertIn(ns + name, data["endpoints"])

    def test_changed_common_source(self):
        source = replay.contents

        def replaced(path):
            data = source(path)
            if "PrefixEight" in path.parts and "MatrixCertificates" in path.parts:
                return data + b"\n"
            return data

        with patch.object(replay, "contents", replaced):
            with self.assertRaisesRegex(ValueError, "prefix import"):
                replay.read_packet("Classification")



class RowPacket(unittest.TestCase):
    def reject(self, mutate, reason):
        read = replay.read
        manifest = replay.HERE / "Evidence/RowBounds/manifest.json"

        def tamper(p):
            data = read(p)
            if p == manifest:
                mutate(data)
            return data

        with patch.object(replay, "read", tamper), self.assertRaisesRegex(ValueError, reason):
            replay.read_packet("RowBounds")

    def test_six_boxes_and_chart(self):
        data = replay.read_packet("RowBounds")[0]
        self.assertEqual(len(data["objects"]), 10)
        self.assertEqual(len(data["endpoints"]), 13)
        for name in ("Seven42.exactRows42", "Eight55.exactRows55", "Eight55H.exactRowsH",
                     "CubicLine.exactRowsC6", "CubicLine.exactRowsC7", "CubicLine.exactRowsC8"):
            self.assertIn("Ch6Upper." + name, data["endpoints"])
        for name in ("degree44_density_iff", "degree44_no_gap_iff", "guarded_rational_control"):
            self.assertIn("MF25.SevenFlag." + name, data["endpoints"])

    def test_unlinked_parent(self):
        self.reject(lambda d: d["parents"].update(Upper="f" * 64), "Upper manifest")

    def test_different_dependency_object(self):
        def mutate(d):
            d["linked"][next(iter(d["linked"]))] = "0" * 64

        self.reject(mutate, "linked object")

    def test_wrong_replay_program(self):
        def mutate(d):
            d["objects"]["Ch6Upper.ChartDensity44"]["script"] = "f" * 64

        self.reject(mutate, "exact replay")

    def test_incomplete_declarations(self):
        self.reject(lambda d: d["modules"].pop("Ch6Upper.OriginalBoundsC7"), "audit coverage")

    def test_receipt_instead_of_fresh(self):
        def mutate(d):
            d["objects"]["Ch6Upper.OriginalBounds55"]["origin"] = "matched four hashes"

        self.reject(mutate, "archived replay")


class Coverage32Packet(unittest.TestCase):
    def reject(self, mutation, expected):
        read = replay.read
        target = replay.HERE / "Evidence/Coverage32/manifest.json"

        def edited(path):
            item = read(path)
            if path == target:
                mutation(item)
            return item

        with patch.object(replay, "read", edited), self.assertRaisesRegex(ValueError, expected):
            replay.read_packet("Coverage32")

    def test_original_coordinates(self):
        packet = replay.read_packet("Coverage32")[0]
        self.assertEqual(packet["roots"], ["JetWords.SixCoverage"])
        for n in range(16):
            self.assertIn(f"JetWords.CaseS{n:02}.Chart", packet["objects"])
        for n in ("six_exact_circuit_volume", "six_all_scales"):
            self.assertIn("JetWords.Six." + n, packet["endpoints"])
        self.assertEqual(packet["objects"]["JetWords.SixCoverage"]["origin"], "leanchecker -v")

    def test_different_group_program(self):
        def change(d):
            next(t for t in d["objects"].values() if "group" in t)["script"] = "1" * 64

        self.reject(change, "sequential replay")

    def test_lost_group_member(self):
        def change(d):
            one = next(t for t in d["objects"].values() if "group" in t)
            one["group"] = one["group"][:1]

        self.reject(change, "invalid replay group|inconsistent replay group")

    def test_new_group(self):
        data = replay.read_packet("Coverage32")[0]
        nodes = data["objects"]
        self.assertEqual(nodes["SixCone00InputData"]["origin"], replay.GRAPH_METHOD)
        self.assertIn("SixMissReduction", nodes["SixCone00InputData"]["group"])

    def test_unchecked_chart(self):
        self.reject(lambda p: p["objects"].pop("JetWords.CaseS15.Chart"), "audit coverage")

    def test_unverified_parent(self):
        self.reject(lambda p: p["parents"].update(SixProbability="1" * 64), "SixProbability manifest")


class IntegerRows(unittest.TestCase):
    def test_checked_rows(self):
        data = replay.read_packet("Central")[0]
        self.assertEqual(len(data["objects"]), 23)
        for case in ("V04", "V05"):
            prefix = "JetWords.Slim." + case + ".Checked."
            self.assertIn(prefix + "checked2107", data["endpoints"])
            self.assertIn(prefix + "passed", data["endpoints"])
        self.assertEqual(data["objects"]["JetWords.Slim.Core"]["origin"], replay.GRAPH_METHOD)

    def test_wrong_order(self):
        with self.assertRaisesRegex(ValueError, "graph order"):
            replay.validate_group(["B", "A"], {"A": b"", "B": b"import A\n"})

    def test_external_return(self):
        with self.assertRaisesRegex(ValueError, "graph target imported"):
            replay.validate_group(["A", "C"], {"A": b"", "B": b"import A\n", "C": b"import B\n"})

    def reject(self, mutate, why):
        read = replay.read
        manifest = replay.HERE / "Evidence/Central/manifest.json"

        def edit(path):
            p = read(path)
            if path == manifest:
                mutate(p["objects"]["JetWords.Slim.Core"])
            return p

        with patch.object(replay, "read", edit), self.assertRaisesRegex(ValueError, why):
            replay.read_packet("Central")

    def test_different_driver(self):
        self.reject(lambda r: r.update(script="5" * 64), "sequential replay")

    def test_missing_member(self):
        self.reject(lambda r: r["group"].pop(), "inconsistent replay group")

    def test_unpaired_object(self):
        self.reject(lambda r: r.update(replayed_object="a" * 64), "object mismatch")


class LowPlanePacket(unittest.TestCase):
    def test_signed_derivative_and_readouts(self):
        p = replay.read_packet("LowPlane")[0]
        self.assertEqual(len(p["modules"]), 6)
        self.assertEqual(len(p["endpoints"]), 17)
        for name in ("signed_scale", "controlled_along", "normal_triple", "physical_root",
                     "monomial_chain", "monomial_low", "LocalPair.cover", "LocalPair.all_low",
                     "LocalPair.uniform_exterior"):
            self.assertIn("JetWords.LowPlane." + name, p["endpoints"])

    def test_missing_final_object(self):
        read = replay.read

        def tamper(path):
            p = read(path)
            if path == replay.HERE / "Evidence/LowPlane/manifest.json":
                del p["objects"]["JetWords.LowTargets"]
            return p

        with patch.object(replay, "read", tamper), self.assertRaisesRegex(ValueError, "audit coverage"):
            replay.read_packet("LowPlane")


class PlaneProgram(unittest.TestCase):
    def test_centered_chart_and_readout(self):
        p = replay.read_packet("Plane56")[0]
        self.assertEqual(set(p["parents"]), {"Upper", "LowPlane"})
        self.assertEqual(len(p["sources"]), 84)
        self.assertEqual(len(p["modules"]), 6)
        self.assertEqual(len(p["endpoints"]), 14)
        self.assertEqual(len(p["linked"]), 13)
        for name in ("disc", "eight_products", "output_head", "free_readout",
                     "solve_readout", "local_of_chart", "pair_of_charts",
                     "chart_analytic", "chart_formula", "jet_sound", "column_sound"):
            self.assertIn("Ch6Upper.Plane56." + name, p["endpoints"])

    def test_changed_parent(self):
        read = replay.read

        def tamper(path):
            p = read(path)
            if path == replay.HERE / "Evidence/Plane56/manifest.json":
                p["linked"]["JetWords.LowTargets"] = "9" * 64
            return p

        with patch.object(replay, "read", tamper), self.assertRaisesRegex(ValueError, "linked object"):
            replay.read_packet("Plane56")


class InverseTools(unittest.TestCase):
    def test_two_centers(self):
        data = replay.read_packet("Inverse56")[0]
        self.assertEqual(set(data["parents"]), {"Upper","Plane56"})
        self.assertEqual(len(data["sources"]),90)
        self.assertEqual(len(data["linked"]),19)
        self.assertEqual(len(data["endpoints"]),10)
        self.assertEqual(len(data["modules"]),6)
        self.assertIn("Ch6Upper.Dyadic224.inverse_estimates_of_certificate", data["endpoints"])
        for n in ("inverse_bound_of_rows", "inverse_control", "move_simple_zero",
                  "rescale_analytic", "equation_analytic", "Pos.step_eval", "Neg.step_eval",
                  "Pos.column00", "Neg.column00"):
            self.assertIn("Ch6Upper.Plane56."+n,data["endpoints"])

    def test_reused_chart(self):
        read = replay.read

        def tamper(path):
            p = read(path)
            if path == replay.HERE / "Evidence/Inverse56/manifest.json":
                p["linked"]["Ch6Upper.Plane56Chart"] = "d" * 64
            return p

        with patch.object(replay,"read",tamper), self.assertRaisesRegex(ValueError,"linked object"):
            replay.read_packet("Inverse56")

    def test_residual_link(self):
        import plane_witnesses as w
        center = [0,2]
        residual = [[1,0]]
        first = [[3,0]]
        text = "def point : List Int := [0, 2]\ndef res : List B224 := [⟨1,0⟩]\ndef col00 : List B224 := [⟨3,0⟩]"
        w.check_base(text,center,residual,first)
        for x,y in (("0, 2","0, 3"),("⟨1,0⟩","⟨1,1⟩"),("⟨3,0⟩","⟨4,0⟩")):
            with self.assertRaisesRegex(ValueError,"mismatch"):
                w.check_base(text.replace(x,y),center,residual,first)


class PositiveChart(unittest.TestCase):
    def test_complete_box(self):
        data = replay.read_packet("Positive56")[0]
        self.assertEqual(set(data["parents"]), {"Inverse56"})
        self.assertEqual(len(data["sources"]), 103)
        self.assertEqual(len(data["linked"]), 23)
        self.assertEqual(len(data["endpoints"]), 19)
        self.assertEqual(len(data["modules"]), 15)
        self.assertEqual(set(data["roots"]), {"Ch6Upper.Plane56Positive"})
        for n in ("at_center", "on_ball", "inverse_branch", "Pos.all_columns",
                  "Pos.errors_eq", "Pos.verified", "Pos.inverse_exists", "Pos.closed_inverse"):
            self.assertIn("Ch6Upper.Plane56." + n, data["endpoints"])
        for name in ("Matrix", "Certificate", *["Columns"+str(i) for i in range(6)],
                     *["Defect"+str(i) for i in range(5)]):
            self.assertIn("Ch6Upper.Plane56Pos" + name, data["objects"])

    def test_signed_columns_and_preconditioner(self):
        import plane_witnesses as w
        import tempfile
        from pathlib import Path
        cols = [[[i, 1]] for i in range(55)]
        matrix = [[-7, 2], [3, 4]]
        with tempfile.TemporaryDirectory() as path:
            root = Path(path)
            for k in range(6):
                raw = "".join(f"def col{j:02d} : List B224 := " + w.balls(cols[j]) + "\n"
                              for j in range(9*k+1, 9*k+10))
                (root / ("Plane56PosColumns"+str(k)+".lean")).write_text(raw, encoding="utf8")
            (root / "Plane56PosMatrix.lean").write_text(
                "def rawInverse : List (List Int) := [\n  [-7, 2],\n  [3, 4]]\n", encoding="utf8")
            w.check_columns(root, "Pos", cols, matrix)
            with self.assertRaisesRegex(ValueError, "column 54"):
                w.check_columns(root, "Pos", cols[:-1]+[[[54, 0]]], matrix)
            with self.assertRaisesRegex(ValueError, "preconditioner"):
                w.check_columns(root, "Pos", cols, [[7, 2], [3, 4]])


class PhysicalPivots(unittest.TestCase):
    def test_original_inputs_and_readouts(self):
        q = replay.read_packet("Pivots56")[0]
        self.assertEqual(set(q["parents"]), {"Plane56", "Scales"})
        self.assertEqual(len(q["sources"]), 88)
        self.assertEqual(len(q["linked"]), 18)
        self.assertEqual(len(q["modules"]), 5)
        self.assertEqual(q["roots"], ["Ch6Upper.Plane56History", "Ch6Upper.Plane56Output"])
        names = ("Word.Trace.computes", "Word.Trace.dilate", "Word.dB", "Word.dF",
                 "Word.dG", "Word.four_factors", "Word.grow", "Word.history",
                 "finalImage_diff", "final_exact", "head_rows", "low_rows",
                 "onto_of_section", "poly_divide", "row_program")
        self.assertEqual(set(q["endpoints"]), {"Ch6Upper.Plane56."+n for n in names})

    def test_wrong_program(self):
        original = replay.contents
        file = replay.HERE / "Lean/Ch6Upper/Plane56Trace.lean"

        def change(p):
            data = original(p)
            return data.replace(b"(14,14,24)", b"(14,14,28)") if p == file else data

        with patch.object(replay, "contents", change), self.assertRaises(ValueError):
            replay.read_packet("Pivots56")


class OppositeSigns(unittest.TestCase):
    def test_realization_in_both_boxes(self):
        data = replay.read_packet("Box56")[0]
        self.assertEqual(set(data["parents"]), {"Positive56", "Inverse56", "LowPlane"})
        self.assertEqual(len(data["sources"]), 119)
        self.assertEqual(len(data["linked"]), 39)
        self.assertEqual(len(data["modules"]), 15)
        self.assertEqual(data["roots"], ["Ch6Upper.Plane56Exact"])
        for n in ("Pos.realization", "Neg.realization", "Pos.enclosure", "Neg.enclosure",
                  "Neg.all_columns", "Neg.verified", "Neg.inverse_exists", "both_signs",
                  "three_coordinates", "all_five", "bounded_high"):
            self.assertIn("Ch6Upper.Plane56." + n, data["endpoints"])
        for suffix in ["Matrix", "Certificate", *["Columns"+str(k) for k in range(6)],
                       *["Defect"+str(k) for k in range(5)]]:
            self.assertIn("Ch6Upper.Plane56Neg"+suffix, data["objects"])

    def test_negative_box_keeps_the_positive_parent(self):
        packet = replay.read_packet("Box56")[0]
        positive = replay.read_packet("Positive56")[0]
        base = "Ch6Upper.Plane56Positive"
        self.assertEqual(packet["linked"][base], positive["objects"][base]["object"])
        self.assertNotIn(base, packet["objects"])
        self.assertNotEqual(positive["objects"]["Ch6Upper.Plane56PosMatrix"]["object"],
                            packet["objects"]["Ch6Upper.Plane56NegMatrix"]["object"])


class BoundaryAxis(unittest.TestCase):
    def test_readout(self):
        data = replay.read_packet("Axis56")[0]
        self.assertEqual(set(data["parents"]), {"Upper"})
        self.assertEqual(len(data["sources"]), 85)
        self.assertEqual(len(data["linked"]), 9)
        self.assertEqual(len(data["modules"]), 11)
        self.assertEqual(data["roots"], ["Ch6Upper.Plane56AxisInverse"])
        for n in ("translated_axis", "original_step", "verified", "kappa", "on_box",
                  "all_columns", "jacobian", "inverse", "centered_readout"):
            self.assertIn("Ch6Upper.Plane56.Axis." + n, data["endpoints"])
        for n in ["Base", "Matrix", "Certificate", *["Columns"+str(k) for k in range(3)],
                  *["Defect"+str(k) for k in range(3)]]:
            self.assertIn("Ch6Upper.Plane56Axis" + n, data["objects"])

    def test_changed_seed_and_modified_inverse(self):
        import axis_witnesses as axis
        original = replay.HERE / "Lean/Ch6Upper/Plane56AxisMatrix.lean"
        real = replay.contents

        def corrupt(p):
            return real(p) + b"-- changed\n" if p == original else real(p)

        with patch.object(replay, "contents", corrupt), self.assertRaises(ValueError):
            replay.read_packet("Axis56")
        with patch.object(axis.Path, "read_bytes", return_value=b"56 1 2 3\n"):
            with self.assertRaises(AssertionError):
                axis.data(original)


class LiftAtBothSigns(unittest.TestCase):
    def test_differentiable_lift(self):
        data = replay.read_packet("Regular56")[0]
        self.assertEqual(set(data["parents"]), {"Box56", "Pivots56", "Inverse56"})
        self.assertEqual(len(data["sources"]), 131)
        self.assertEqual(len(data["linked"]), 61)
        self.assertEqual(len(data["modules"]), 5)
        self.assertEqual(data["roots"], ["Ch6Upper.Plane56LiftAll"])
        for n in ("find_root", "SimpleRoot.lift", "SimpleRoot.regular", "Realized.history",
                  "regular_from_branches", "regular_three_coordinates"):
            self.assertIn("Ch6Upper.Plane56." + n, data["endpoints"])
        for n in ("NegCertificate", "Positive", "Implicit", "Exact", "History"):
            self.assertIn("Ch6Upper.Plane56" + n, data["linked"])
        self.assertEqual(set(data["objects"]), {"Ch6Upper.Plane56"+s for s in
            ("Motion", "LocalProgram", "Regular", "AffineMotion", "LiftAll")})


class CentralSix(unittest.TestCase):
    def test_final_rows(self):
        p = replay.read_packet("Central06")[0]
        self.assertEqual(len(p["objects"]), 5)
        self.assertEqual(len(p["linked"]), 7)
        self.assertIn("JetWords.Slim.V06.Checked.passed", p["endpoints"])
        self.assertIn("JetWords.Slim.V06.Checked.checked2107", p["endpoints"])


class Coverage44Packet(unittest.TestCase):
    def test_actual_seven(self):
        p = replay.read_packet("Coverage44")[0]
        self.assertEqual(p["roots"], ["JetWords.SevenCoverage"])
        self.assertEqual(len(p["linked"]), 190)
        self.assertEqual(len(p["objects"]), 229)
        self.assertEqual(set(p["parents"]), set(replay.PARENTS["Coverage44"]))
        self.assertEqual({m for m, x in p["objects"].items() if "receipt_sha256" in x},
                         {"SevenVolumeChunk", "SevenVolumeChunkBridge", "SevenVolumeListFold"})
        for i in range(11):
            self.assertIn(f"JetWords.Regions.Checked{i:02}", p["objects"])
        for n in ("seven_all_scales", "actual_boxes", "original_cube", "original_cube_measurable"):
            self.assertIn("JetWords.Seven." + n, p["endpoints"])
        for i in range(2, 11):
            self.assertIn(f"JetWords.Slim.V{i:02}.CheckedResult", p["linked"])

    def reject(self, mutate, expected):
        read = replay.read
        target = replay.HERE / "Evidence/Coverage44/manifest.json"

        def edited(path):
            data = read(path)
            if path == target:
                mutate(data)
            return data

        with patch.object(replay, "read", edited), self.assertRaisesRegex(ValueError, expected):
            replay.read_packet("Coverage44")

    def test_switched_case(self):
        def replace(data):
            data["linked"]["JetWords.Slim.V07.CheckedResult"] = data["linked"]["JetWords.Slim.V06.CheckedResult"]

        self.reject(replace, "linked object digests")

    def test_lost_region(self):
        def remove(data):
            data["objects"].pop("JetWords.Regions.Checked00")

        self.reject(remove, "audit coverage")

    def test_changed_manifest(self):
        def remove(data):
            data["parents"].update({"RowChecks": "a" * 64})

        self.reject(remove, "RowChecks manifest")

    def test_replaced_root(self):
        def replace(data):
            data["objects"]["JetWords.SevenCoverage"]["replayed_object"] = "f" * 64

        self.reject(replace, "object mismatch")


if __name__ == "__main__":
    unittest.main()
