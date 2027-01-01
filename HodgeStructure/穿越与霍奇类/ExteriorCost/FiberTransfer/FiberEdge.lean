import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace FiberTransfer
variable {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k] [FloorRing k]

theorem lift_interval (x y l : k) (hl : 1 < l) :
    ∃ z : ℤ, x < y + z ∧ y + z < x + l := by
  refine ⟨⌊x-y⌋+1, ?_⟩
  rw [Int.cast_add,Int.cast_one]
  exact ⟨by linarith [Int.lt_floor_add_one (x-y)],by linarith [Int.floor_le (x-y)]⟩


theorem correct_edge (x y l b : k) (hl : 1 ≤ l) (hb : 1 < b) :
    ∃ u v : k, 0<u ∧ 0<v ∧ u+v=b ∧ ∃ z : ℤ, x+u*l=y+z := by
  have hp : 0 < l := by linarith
  have hs : 1 < b*l := by nlinarith
  obtain ⟨z,hg,hh⟩ := lift_interval x y (b*l) hs
  refine ⟨(y+z-x)/l, b-((y+z-x)/l), div_pos (by linarith) hp, ?_, ?_, z, ?_⟩
  · exact sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  · exact add_sub_cancel _ _
  · rw [div_mul_cancel₀ _ hp.ne', add_sub_cancel]

end FiberTransfer
