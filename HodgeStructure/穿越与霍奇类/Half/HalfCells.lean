import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace HalfTest

def Miss (u v : ℝ) : Prop := (-1 < u ∧ u < 1) ∨ (-1 < v ∧ v < 1)

theorem cells {a b c d e f g h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hs : a+b+c+d = 6) (ht : e+f+g+h = 6)
    (x1 : Miss a e) (x2 : Miss b (-f)) (x3 : Miss (-c) g) (x4 : Miss (-d) (-h))
    (x12 : Miss (a+b) (e-f)) (x13 : Miss (a-c) (e+g))
    (x14 : Miss (a-d) (e-h)) (x23 : Miss (b-c) (g-f))
    (x24 : Miss (b-d) (-(f+h))) (x34 : Miss (-(c+d)) (g-h)) : False := by
  unfold Miss at *
  grind

end HalfTest
