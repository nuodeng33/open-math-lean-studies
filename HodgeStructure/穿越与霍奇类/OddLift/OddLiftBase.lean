import Mathlib.RingTheory.Norm.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

namespace OddLift

open Matrix Module TensorProduct

def Root {L : Type*} [CommRing L] (a : L) : Prop := ∃ r : L, r^2 = a

variable {L : Type*} [Field L] {a b : L}

theorem divide_odd (n : ℕ) (ha : a ≠ 0) (hb : b^2 = a^(2*n+1)) :
    (b / a^n)^2 = a := by
  rw [div_pow, hb, pow_add, pow_one, mul_comm 2 n, pow_mul, mul_comm,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ ha))]

theorem at_odd {m : ℕ} (hm : Odd m) (hb : b^2 = a^m) : Root a := by
  by_cases h : a = 0
  · exact ⟨0, by rw [h, zero_pow (by decide : 2 ≠ 0)]⟩
  obtain ⟨n, hn⟩ := hm
  exact ⟨_,divide_odd n h (by rw [← hn]; exact hb)⟩

end OddLift
