import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Ring.Int.Defs

namespace MF25.CSixthLinear

/-- Eliminate the two auxiliary coordinates before cancelling D. -/
theorem linear_obstruction {K : Type*} [Field K] [CharZero K] {D Y B S U H : K}
    (hd : D ≠ 0) (hy : Y ≠ 0)
    (e₁ : 3*B + 2*D*S + 33*D*U/4 = 0)
    (e₂ : B = D*U - Y/4)
    (e₃ : H = 8*S^2 + 24*S*U)
    (e₄ : -32*D*S^2 + 24*D*S*U - 24*B*S + 24*B*U - 3*D*H/2 = 0) :
    33*U^2 - 19*U*S + 14*S^2 = 0 ∧ S ≠ 0 ∧ U ≠ 0 ∧ H ≠ 0 := by
  have hq : 33*U^2 - 19*U*S + 14*S^2 = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination 4*(U-S)*e₁ - 3*D*e₃/4 - e₄/2
  have hn : ¬ (S = 0 ∧ U = 0) := by
    rintro ⟨hs, hu⟩
    apply hy
    linear_combination 4*e₂ - 4*e₁/3 + 8*D*hs/3 + 15*D*hu
  have hs : S ≠ 0 := by
    intro hz
    apply pow_ne_zero 2 (show U ≠ 0 from fun hu => hn ⟨hz, hu⟩)
    linear_combination (hq + (19*U-14*S)*hz)/33
  have hu : U ≠ 0 := by
    intro hz
    apply pow_ne_zero 2 hs
    linear_combination (hq - (33*U-19*S)*hz)/14
  refine ⟨hq, hs, hu, ?_⟩
  intro hz
  have hl : S + 3*U = 0 := by
    apply mul_left_cancel₀ hs
    linear_combination (hz - e₃)/8
  apply pow_ne_zero 2 hu
  linear_combination (hq - (14*S - 61*U)*hl)/216

theorem even_scale {m n : ℤ} (he : 7*m = 8*n) : Even m := by
  exact ⟨4*n - 3*m, by omega⟩

#print axioms linear_obstruction
#print axioms even_scale

end MF25.CSixthLinear
