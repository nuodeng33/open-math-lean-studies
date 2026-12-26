"""Offline inventory and rejection tests. No subprocess or Lean invocation."""
import copy
import unittest
import jobs


class Inputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = jobs.inputs()

    def test_separate_exact_closures(self):
        plan=self.plan
        self.assertEqual(len(plan['base']),626)
        self.assertEqual(len(plan['oldnames']),19)
        self.assertEqual(len(jobs.layout(plan)),22)
        self.assertTrue(set(plan['base']).isdisjoint(plan['extensions']))
        self.assertEqual(plan['extensions']['QuotaRolling']['imports'],['RestrictedEnd','AvailableQuotas'])
        self.assertEqual(len(plan['claims']),6)

    def test_import_list(self):
        plan=copy.deepcopy(self.plan)
        plan['extensions']['QuotaRolling']['imports'].pop()
        with self.assertRaisesRegex(ValueError,'import list'):
            jobs.layout(plan)

    def test_source_hash(self):
        plan=copy.deepcopy(self.plan)
        plan['extensions']['SourceCapacity']['source']='0'*64
        with self.assertRaisesRegex(ValueError,'source'):
            jobs.layout(plan)

    def test_missing_audit(self):
        with self.assertRaisesRegex(ValueError,'declaration scope'):
            jobs.inspect(self.plan,b'')

    def test_untrusted_parent(self):
        path=jobs.ROOT/'plan.json'
        with self.assertRaisesRegex(ValueError,'trusted limits receipt'):
            jobs.limits(self.plan,path,'0'*64)
        with self.assertRaises((KeyError, ValueError)):
            jobs.limits(self.plan,path,jobs.sha(path.read_bytes()))

if __name__=='__main__':
    unittest.main()
