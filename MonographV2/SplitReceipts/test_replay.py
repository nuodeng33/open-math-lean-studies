"""Reject damaged partitions and incomplete independent kernel records."""
from pathlib import Path
import argparse
import unittest
import sys

import replay as r

ROOT = r.HERE.parent.parent


class Partition(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tag = "238"
        index = r.json.loads((r.HERE/"Index.json").read_bytes())["jobs"][tag]
        cls.raw = (r.HERE/"Evidence/238.b64").read_bytes().strip()
        summary,cls.rec = r.verify(ROOT,tag,cls.raw,index["receipt"])
        if summary!=index:
            raise ValueError("reference receipt")
        cls.d = r.load_driver(ROOT)
        cls.j,cls.plan,cls.case,cls.files = cls.d.load(ROOT,tag)
        cls.m,cls.cuts = next(iter(cls.rec["cuts"].items()))

    def alter(self, **kw):
        bad = dict(self.rec,**kw)
        with self.assertRaises((KeyError,TypeError,ValueError)):
            self.d.verify(self.j,"238",self.plan,self.case,self.files,bad)

    def test_identity(self):
        for k in ("driver","plan","lean"):
            with self.subTest(k=k):
                self.alter(identity=dict(self.rec["identity"],**{k:"0"*64}))
        self.alter(identity=dict(self.rec["identity"],flags=["--trust=1"]))

    def test_parts(self):
        self.alter(cuts=dict(self.rec["cuts"],unknown=[1]))
        for cuts in ([], [0,*self.cuts], self.cuts+[self.cuts[-1]], [self.cuts[-1]+1]):
            with self.subTest(cuts=cuts), self.assertRaises(ValueError):
                list(self.d.expand(self.m,self.files[self.m],cuts))
        end = self.rec["order"][-1]
        with self.assertRaises(ValueError):
            list(self.d.expand(end,self.files[end],[1]))
        with self.assertRaises(ValueError):
            list(self.d.expand(self.m,self.files[self.m].replace(b"def ",b"example ",1),self.cuts))

    def test_sources_and_objects(self):
        head = self.rec["order"][0]
        for k in ("src","src_after","obj","obj_after","imports"):
            item = dict(self.rec["objects"][head])
            item[k] = "z"*64
            with self.subTest(k=k):
                self.alter(objects=dict(self.rec["objects"],**{head:item}))

    def test_replay_scope(self):
        batch = self.rec["order"][:self.d.KERNEL_BATCH]
        log = self.rec["logs"]["Kernel0000.log"]
        with self.assertRaises(ValueError):
            self.j.check_kernel(log+log,batch)
        with self.assertRaises(ValueError):
            self.j.check_kernel(log,batch+[self.rec["order"][-1]])
        with self.assertRaises(ValueError):
            self.j.clean("panic\nwarning: something","log")
        with self.assertRaises(ValueError):
            self.j.axioms(self.rec["logs"][self.rec["order"][-1]+".strict.log"],[])

    def test_terminal(self):
        self.alter(goals=[])
        self.alter(axioms={})
        self.alter(exit={})
        self.alter(probes={})
        self.alter(table={})

    def test_packet(self):
        with self.assertRaisesRegex(ValueError,"packet hash"):
            r.verify(ROOT,"238",self.raw[:-1],self.d.digest(self.raw))
        with self.assertRaisesRegex(ValueError,"system label"):
            r.verify(ROOT,"axis",self.raw,self.d.digest(self.raw))


if __name__=="__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--repo",type=Path,default=ROOT)
    a,rest = p.parse_known_args()
    ROOT = a.repo
    unittest.main(argv=[sys.argv[0],*rest])
