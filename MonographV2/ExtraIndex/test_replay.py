"""Check the decoded inputs and rejection of altered historical evidence."""
import argparse
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch

import replay as r

ROOT = r.HERE.parent.parent


class Extra(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.d = r.load_decoder(ROOT)
        cls.rows = cls.d.read_archive((ROOT/"Monograph/ABC/ReviewB/bases.json.xz").read_bytes())
        cls.index,cls.src,cls.items = r.inspect(ROOT)

    def call(self, i, *, shared=False, first=None, last=None, archive=None):
        name = r.MODULE + ("Family157" if shared else f"Sys{i:03d}")
        left = self.src.get(name+"Part000",self.src[name]).decode()
        right = self.src[name].decode()
        return r.statement(self.d, self.rows if archive is None else archive, i, first or left,
                           last or right, shared)

    def test_index_counts(self):
        cs = self.index["claims"]
        self.assertEqual(len(cs),36)
        self.assertEqual(sum(map(len,cs.values())),38)
        self.assertEqual(sum(v[0]["equations"] for v in cs.values()),544)
        self.assertEqual(sum(v[0]["terms"] for v in cs.values()),29566)
        self.assertEqual({i for i,v in cs.items() if v[0]["target"]!="1"},{"178","186"})
        self.assertEqual(sum(v[0]["characteristic"]==31 for v in cs.values()),31)
        self.assertEqual(sum(v[0]["characteristic"]==10007 for v in cs.values()),5)
        self.assertEqual(len(self.src),397)
        self.assertEqual(sum(bool(x["object_sha256"]) for x in self.index["records"].values()),372)

    def test_absolute_order(self):
        self.assertLess(self.index["order"].index(r.MODULE+"Sys031Part000"),
                        self.index["order"].index(r.MODULE+"Sys031"))
        for i in (158,162):
            a,b = self.index["claims"][str(i)]
            self.assertEqual(a["row_sha256"],b["row_sha256"])
            self.assertNotEqual(a["module"],b["module"])

    def test_clean_build_plan(self):
        import build
        from itertools import chain
        c,pins,files,deps,goals = build.setup(ROOT)
        probes = list(build.probes(c,list(files),goals))
        self.assertEqual((len(pins),len(probes)),(9,17))
        self.assertEqual(list(chain.from_iterable(p[1] for p in probes)),list(files))
        names = [g for _,_,printed,_ in probes for g in printed]
        self.assertEqual((len(names),len(set(names))),(42,42))
        self.assertEqual([g for g in names if ".family157_" in g],
                         [r.NS+f"family157_{j}_unit_ideal" for j in r.FAMILY])
        for _,batch,ends,probe in probes:
            self.assertEqual(probe.count(b"import all "),len(batch))
            self.assertEqual(probe.count(b"#print axioms "),len(ends))
        kernel = list(build.groups(list(files),12))
        self.assertEqual(len(kernel),34)
        self.assertEqual(list(chain.from_iterable(t for _,t in kernel)),list(files))
        for m in files:
            self.assertEqual(len(deps[m]),len(set(deps[m])))

    def test_invalid_build(self):
        import build
        inputs = build.setup(ROOT)
        c,pins,*_ = inputs
        with self.assertRaisesRegex(ValueError,"version"):
            build.identity(c,pins,"Lean 4.36.0")
        version = "Lean 4.37.1 "+c.LEAN
        meta = build.identity(c,pins,version)
        bad = dict(meta,flags=["--trust=1"])
        with self.assertRaisesRegex(ValueError,"identity"):
            build.verify(inputs,{"identity":bad})
        with self.assertRaisesRegex(ValueError,"modules"):
            build.verify(inputs,{"identity":meta,"order":[],"objects":{}})

    def test_archive(self):
        raw = (r.HERE/"History.zip").read_bytes()
        with self.assertRaisesRegex(ValueError,"digest"):
            r.content(raw[:-1])

    def test_generators(self):
        f = self.src[r.MODULE+"Sys031Part000"].decode()
        raw = re.sub("0x[0-9a-f]+","0x1",f,count=1)
        with self.assertRaises(ValueError):
            self.call(31,first=raw)

    def test_fuel(self):
        z = self.src[r.MODULE+"Sys031"].decode()
        with self.assertRaisesRegex(ValueError,"truncated row"):
            self.call(31,last=z.replace(" 1926 "," 1 "))

    def test_missing_inverse(self):
        a = list(self.rows)
        g,n,t,*rest = a[159]
        a[159] = [g,n,t.rsplit(",",1)[0],*rest]
        with self.assertRaisesRegex(ValueError,"generators"):
            self.call(159,shared=True,archive=a)

    def test_guard(self):
        z = self.src[r.MODULE+"Family157"].decode()
        with self.assertRaisesRegex(ValueError,"generators"):
            self.call(157,shared=True,last=z.replace("0x100400000001000000000000001e","0x1"))

    def test_ideal_statement(self):
        z = self.src[r.MODULE+"Sys178"].decode()
        with self.assertRaisesRegex(ValueError,"ideal expression"):
            self.call(178,last=z.replace("10007 10 tc.1","10007 10 tc.2"))

    def test_all_directions(self):
        for i in (178,186):
            z = self.src[r.MODULE+f"Sys{i}"].decode()
            for x in ("1","32","1073741824","1099511627776","35184372088832"):
                with self.subTest(i=i,x=x), self.assertRaisesRegex(ValueError,"direction"):
                    self.call(i,last=z.replace("([("+x+", 1)]","([(0, 1)]"))

    def test_wrong_object(self):
        k = "leanlogs/Sys031.strict.ok"
        bad = dict(self.items)
        bad[k] = re.sub(rb"[0-9a-f]{64}  objects/",b"d"*64+b"  objects/",bad[k])
        with self.assertRaisesRegex(ValueError,"differing objects"):
            r.manifests(bad,"Sys031")

    def test_wrong_checker_log(self):
        bad = dict(self.items)
        bad["leanlogs/Sys029.checker.log"] = b"failed"
        with self.assertRaisesRegex(ValueError,"checker output"):
            r.manifests(bad,"Sys029")

    def test_truncated_part(self):
        bad = dict(self.items)
        k = "src/BReflection/TransferExtra/Sys178Part000.lean"
        bad[k] = bad[k][:-1]
        with self.assertRaisesRegex(ValueError,"receipt"):
            r.manifests(bad,"Sys178Part000")

    def test_index_pin(self):
        with patch.object(r,"INDEX","0"*64), self.assertRaisesRegex(ValueError,"index mismatch"):
            r.inspect(ROOT)


if __name__=="__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--repo",type=Path,default=ROOT)
    args,remain = p.parse_known_args()
    ROOT = args.repo
    unittest.main(argv=[sys.argv[0],*remain])
