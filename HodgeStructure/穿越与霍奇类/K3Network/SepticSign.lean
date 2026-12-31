import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

namespace Septic
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A pure braid changes exactly two signs. The zero move is included at i = r. -/
def move (r i j : I) : ZMod 2 :=
  (if i = j then 1 else 0) + (if r = j then 1 else 0)

theorem twoCancel (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul]
  have t : (2 : ZMod 2) = 0 := by decide
  rw [t, zero_mul]

theorem anchored (r : I) (v : I → ZMod 2) (j : I) :
    (∑ i, v i * move r i j) =
      v j + (∑ i, v i) * (if r = j then 1 else 0) := by
  simp_rw [move, mul_add]
  rw [sum_add_distrib]
  by_cases h : r = j <;> simp [h]

/-- On an odd set, every sign pattern can be obtained modulo simultaneous reversal. -/
theorem reach (r : I) (h : Odd (Fintype.card I)) (x : I → ZMod 2) :
    ∃ (v : I → ZMod 2) (a : ZMod 2), ∀ j, (∑ i, v i * move r i j) = x j + a := by
  let a := ∑ i, x i
  let v := fun i => x i + a
  have card : (Fintype.card I : ZMod 2) = 1 := by
    obtain ⟨m, hm⟩ := h
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
    have t : (2 : ZMod 2) = 0 := by decide
    rw [t, zero_mul, zero_add]
  have hv : ∑ i, v i = 0 := by
    unfold v
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card, one_mul]
    exact twoCancel a
  refine ⟨v, a, fun j => ?_⟩
  rw [anchored, hv, zero_mul, add_zero]
end Septic
