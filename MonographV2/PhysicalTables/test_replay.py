"""Reject altered entries in each of the two independent matrix checks."""
import unittest
from unittest.mock import patch
import replay as r


class TestTables(unittest.TestCase):
    def test_primes(self):
        for attr, n in (("M", 2915), ("M", 421)):
            with self.subTest(mod=n), patch.object(r, attr, n), self.assertRaises(ValueError):
                r.run()

    def test_marks(self):
        with patch.object(r, "MARKS", r.MARKS[:-1]), self.assertRaisesRegex(ValueError, "marks"):
            r.fiber()

    def test_scales(self):
        with patch.object(r, "SCALES", (151, 473, 2294)), self.assertRaisesRegex(ValueError, "scales"):
            r.fiber()

    def test_signs(self):
        with patch.object(r, "INTERVALS", [("1", "1")] + r.INTERVALS[1:]), self.assertRaisesRegex(ValueError, "intervals"):
            r.fiber()

    def test_quintic(self):
        real = r.read
        def changed(name, *args):
            return real(name, *args).replace("271227111638996584305600", "271227111638996584305601")
        with patch.object(r, "read", changed), self.assertRaisesRegex(ValueError, "marks"):
            r.fiber()

    def test_affine_row(self):
        real = r.read
        def changed(name, *args):
            return real(name, *args).replace("471918521393*", "471918521394*")
        with patch.object(r, "read", changed), self.assertRaisesRegex(ValueError, "quintic"):
            r.fiber()

    def test_contact(self):
        real = r.read
        def changed(name, *args):
            return real(name, *args).replace("140, 400, 16", "140, 400, 17")
        with patch.object(r, "read", changed), self.assertRaisesRegex(ValueError, "extended row table"):
            r.seven()

    def test_high_word(self):
        real = r.read
        def changed(name, *args):
            return real(name, *args).replace("def wordsC00 : List ℕ :=\n  [",
                                            "def wordsC00 : List ℕ :=\n  [99")
        with patch.object(r, "read", changed), self.assertRaisesRegex(ValueError, "row length"):
            r.seven()

    def test_solve(self):
        matrix = r.matrix
        def altered(s, var):
            a = matrix(s, var)
            if var == "B":
                a[8][15] = (a[8][15] + 1) % r.M
            return a
        with patch.object(r, "matrix", altered), self.assertRaisesRegex(ValueError, "inverse product"):
            r.entry(0)

    def test_swap(self):
        entry = r.entry
        def altered(i):
            key, xs = entry(i)
            if i == 0:
                xs[-1] += 1
            return key, xs
        with patch.object(r, "entry", altered), self.assertRaisesRegex(ValueError, "independence"):
            r.five()

    def test_repeat(self):
        def constant(i):
            key = list((a,p,q) for a in r.SCALES for p in r.MARKS for q in r.MARKS if p != q)[i]
            return key, [13, 17, 43, 107]
        with patch.object(r, "entry", constant), self.assertRaisesRegex(ValueError, "separation"):
            r.five()


if __name__ == "__main__":
    unittest.main()
