"""Adversarial checks of imported objects and each new Lean record."""
import copy
import json
import unittest
from unittest.mock import patch
import replay as q


class JointEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        data = q.raw(q.HERE / "manifest.json")
        q.check(q.digest(data) == q.PIN, "manifest")
        cls.pack = json.loads(data)
        cls.local, cls.sources, cls.order = q.inventory(cls.pack)
        q.verify_local(cls.pack, cls.local)

    def test_chapter_links(self):
        names = q.modules(self.pack["parts"])
        for k in ("Record", "LargeReadout", "Thin"):
            self.assertIn(k, names)
        self.assertIn(q.CONE, self.pack["linked"])
        self.assertIn("Hist56.RegisterPrefix", self.pack["linked"])
        self.assertIn("Ch6Upper.Plane56Trace", self.pack["linked"])
        self.assertIn("Ch6Upper.Plane56HeadRows", self.pack["linked"])
        for claim in ("Word.Trace.record56", "QuarticLine.large_quartic",
                      "ThinError.compare", "ThinError.on_closed_difference"):
            self.assertIn("Ch6Upper.Plane56." + claim, self.pack["endpoints"])

    def test_original_gap_and_exact_degree(self):
        verified = self.pack["endpoints"]
        for name in ("ThinError.seven_gap", "ThinError.eight_gap", "ThinError.exact_sphere_lub",
                     "Intervals.degree56_gap_iff_overlap", "Intervals.positive_error_iff_overlap",
                     "Intervals.degree56_typical_iff", "Intervals.degree56_gap_iff_rational_graph",
                     "Axis.lower_estimate"):
            self.assertIn("Ch6Upper.Plane56." + name, verified)
        for m in ("Hist56.Canonical", "Hist56.PhysicalFlags", "Ch6Upper.CubicLineCert8"):
            self.assertIn(m, self.pack["linked"])
        with self.assertRaises(ValueError):
            q.modules([p for p in self.pack["parts"] if p != "Closure"])

    def test_interval_bounds_and_program_inputs(self):
        for name in ("Intervals.degree56_overlap_geometry", "Intervals.projected_contacts",
                     "Intervals.inradius_bounds", "Intervals.attained_radii",
                     "Intervals.overlap_contacts", "Intervals.uniform_incidence",
                     "Intervals.unbounded_vertices", "Axis.axis_seed", "Axis.small_in_full",
                     "QuarticLine.exterior_image", "QuarticLine.missed_line"):
            self.assertIn("Ch6Upper.Plane56." + name, self.pack["endpoints"])
        for m in ("Ch6Upper.Plane56AxisInverse", "Ch6Upper.Plane56LiftAll"):
            self.assertIn(m, self.pack["linked"])

    def test_two_sided_comparison(self):
        for name in ("Dominant.raw_compare", "Dominant.listed_compare", "Dominant.upper_estimate",
                     "ThinError.comparison_with_entire_image", "ThinError.reduced_gap",
                     "ThinError.conditional_exponent", "ThinError.conditional_gap"):
            self.assertIn("Ch6Upper.Plane56." + name, self.pack["endpoints"])
        for part in ("Axis", "Transfer", "Bounds"):
            with self.subTest(part=part), self.assertRaises(ValueError):
                q.modules([p for p in self.pack["parts"] if p != part])

    def test_plan(self):
        for labels in [[], ["Readouts", "Readouts"], ["Histories"], ["Transfer"], ["unknown"]]:
            with self.subTest(labels=labels), self.assertRaises(ValueError):
                q.modules(labels)
        with self.assertRaises(ValueError):
            q.graph(self.pack["parts"], {})

    def test_fingerprints(self):
        for name in self.local:
            for key in ("object", "replayed", "strict", "kernel", "driver", "source", "targets"):
                with self.subTest(module=name, key=key), self.assertRaises(ValueError):
                    changed = copy.deepcopy(self.pack)
                    record = changed["objects"][name]
                    record[key] = [] if key == "targets" else "0"*64
                    q.verify_local(changed, self.local)

    def test_audit_scope(self):
        for key in ("inspection", "log", "counts", "endpoints", "objects"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                changed = copy.deepcopy(self.pack)
                changed[key] = "0"*64 if key in ("inspection", "log") else {}
                q.verify_local(changed, self.local)

    def test_external_bindings(self):
        parents = q.catalogue(q.modules(self.pack["parts"]))
        with patch.object(q, "catalogue", return_value=parents):
            for key in ("linked", "order", "sources", "roots"):
                with self.subTest(key=key), self.assertRaises(ValueError):
                    changed = copy.deepcopy(self.pack)
                    changed[key] = [] if key in ("order", "roots") else {}
                    q.inventory(changed)
            for f in self.pack["linked"]:
                with self.subTest(parent=f), self.assertRaises(ValueError):
                    changed = copy.deepcopy(self.pack)
                    changed["linked"][f] = "0"*64
                    q.inventory(changed)


if __name__ == "__main__":
    unittest.main()
