"""Negative controls for cross-platform row certificates."""
import copy
import json
import unittest

import row_receipts as check
from row_receipts import data, replay, rows


class Reports(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = rows.inventory()
        cls.tag = min(check.PINS)
        folder = check.FOLDER / cls.tag
        cls.report = json.loads(data(folder / "verified.json"))
        cls.logs = {f.name: data(f) for f in folder.glob("*.log")}
        base = replay.read_packet("Central")[0]
        cls.common = {name: base["objects"][name] for name in rows.BASE}

    def test_reference(self):
        table = check.verify_report(self.report, self.tag, self.plan, self.logs, self.common)
        self.assertEqual(len(table), 12)
        self.assertEqual(sum(item[1] for item in table.values()), 214)

    def reject(self, issue, change):
        report, logs = copy.deepcopy(self.report), dict(self.logs)
        change(report, logs)
        with self.assertRaisesRegex(ValueError, issue):
            check.verify_report(report, self.tag, self.plan, logs, self.common)

    def test_changed_graph(self):
        self.reject("source", lambda r, l: r["objects"]["JetWords.Slim.Graph"].update(source="b" * 64))

    def test_different_shared_object(self):
        self.reject("shared dependency",
                    lambda r, l: r["objects"]["JetWords.Norm"].update(object="f" * 64))

    def test_wrong_inspection(self):
        self.reject("inspection program", lambda r, l: r.update(inspection="9" * 64))

    def test_lost_chart(self):
        self.reject("kernel coverage", lambda r, l: r["replayed"].pop())

    def test_different_order(self):
        self.reject("kernel log", lambda r, l: r["replayed"].reverse())

    def test_edited_output(self):
        self.reject("inspection log", lambda r, l: l.update({"Inspect.log": b""}))

    def test_changed_report(self):
        self.reject("declaration table", lambda r, l: r["modules"]["JetWords.Norm"].__setitem__(0, 0))

    def test_endpoint_substitution(self):
        self.reject("endpoints", lambda r, l: r["endpoints"].clear())


class UnionIndex(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = rows.inventory()
        cls.reports = {k: json.loads(data(check.FOLDER / k / "verified.json")) for k in check.PINS}
        cls.common = replay.read_packet("Central")[0]["objects"]

    def joined(self, reports):
        return check.union_index(reports, self.plan, self.common)

    def test_union(self):
        manifest = self.joined(self.reports)
        self.assertEqual(len(manifest["objects"]), 42)
        self.assertEqual(len(manifest["roots"]), 6)
        self.assertEqual(manifest, replay.read(check.FOLDER / "manifest.json"))

    def test_lost_case(self):
        reports = dict(self.reports)
        reports.pop("03")
        with self.assertRaisesRegex(ValueError, "case coverage"):
            self.joined(reports)

    def test_shared_import(self):
        reports = copy.deepcopy(self.reports)
        reports["10"]["objects"]["JetWords.Slim.Core"]["object"] = "e" * 64
        with self.assertRaisesRegex(ValueError, "conflicting import"):
            self.joined(reports)

    def test_data_import(self):
        reports = copy.deepcopy(self.reports)
        reports["07"]["objects"]["JetWords.Slim.V07.Data"]["object"] = "e" * 64
        with self.assertRaisesRegex(ValueError, "cross-platform mismatch"):
            self.joined(reports)

    def test_inconsistent_counts(self):
        reports = copy.deepcopy(self.reports)
        reports["10"]["modules"]["JetWords.Place"][0] += 1
        with self.assertRaisesRegex(ValueError, "inconsistent declaration counts"):
            self.joined(reports)


if __name__ == "__main__":
    unittest.main()
