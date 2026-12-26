"""Rejections with valid inputs except for one altered record or transcript."""
import copy
import unittest

import replay as r


class QuotaChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan, cls.rec, cls.logs, cls.base, cls.identity = r.evidence()

    def rejects(self, edit):
        d, log = copy.deepcopy(self.rec), dict(self.logs)
        edit(d, log)
        with self.assertRaises((KeyError, ValueError)):
            r.jobs.verify(self.plan, d, log, self.base, self.identity)

    def test_wrong_anchors(self):
        for n in self.identity:
            with self.subTest(name=n):
                self.rejects(lambda d, log: d.update({n:None}))

    def test_wrong_module(self):
        for n in ("source", "imports", "object", "artifacts"):
            with self.subTest(name=n):
                self.rejects(lambda d, log: d["objects"]["QuotaRolling"].update({n:"!"}))
        self.rejects(lambda d, log: d["objects"].pop("AvailableQuotas"))
        self.rejects(lambda d, log: d["replayed"].reverse())
        self.rejects(lambda d, log: d["modules"].pop("QuotaRolling"))

    def test_reject_missing_logs(self):
        for name in self.logs:
            with self.subTest(name=name):
                self.rejects(lambda d, log: log.pop(name))

    def test_altered_log_even_if_rehashed(self):
        for key, bad in (("QuotaRolling.strict.log", b"warning: forged log"),
                         ("QuotaRolling.kernel.log", b"replaying AvailableQuotas"),
                         ("Inspect.log", b"")):
            def alter(record, logs):
                logs[key] = bad
                record["logs"][key]["sha256"] = r.jobs.sha(bad)
            with self.subTest(name=key):
                self.rejects(alter)

    def test_tampered_packet(self):
        source = (r.HERE / "quota.b64").read_bytes().strip()
        with self.assertRaisesRegex(ValueError, "transport"):
            r.packet(source[:-1], r.PACKET, r.RECEIPT)
        with self.assertRaisesRegex(ValueError, "uncompressed"):
            r.packet(source, r.PACKET, r.LIMITS)


if __name__ == "__main__":
    unittest.main()
