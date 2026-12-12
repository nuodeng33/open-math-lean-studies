import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace MF25.EighthCubic

variable {F : Type*} [Field F]

/-- The product of two nonzero binary linear forms is nonzero. -/
theorem product_nonzero (a b c d : F) (hab : a ≠ 0 ∨ b ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0) :
    a * c ≠ 0 ∨ a * d + b * c ≠ 0 ∨ b * d ≠ 0 := by
  by_cases ha : a = 0
  · have hb := hab.resolve_left (not_not.mpr ha)
    rcases hcd with hc | hd
    · exact Or.inr (Or.inl (by simpa [ha] using mul_ne_zero hb hc))
    · exact Or.inr (Or.inr (mul_ne_zero hb hd))
  by_cases hc : c = 0
  · have hd := hcd.resolve_left (not_not.mpr hc)
    exact Or.inr (Or.inl (by simpa [hc] using mul_ne_zero ha hd))
  exact Or.inl (mul_ne_zero ha hc)

open Matrix

/-- The two free coordinates cannot cancel the three product coefficients. -/
theorem matrix_exclusion (T : Matrix (Fin 5) (Fin 5) F) (hT : T.det ≠ 0)
    (a b c d h w : F) (hab : a ≠ 0 ∨ b ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0) :
    T *ᵥ ![a * c, a * d + b * c, b * d, h, w] ≠ 0 := by
  let z : Fin 5 → F := ![a * c, a * d + b * c, b * d, h, w]
  intro hz
  have hzero : T.det • z = 0 := by
    rw [← one_mulVec z, ← smul_mulVec, ← adjugate_mul, ← mulVec_mulVec]
    exact congrArg (T.adjugate.mulVec) hz |>.trans (mulVec_zero _)
  have hvec : z = 0 := (smul_eq_zero.mp hzero).resolve_left hT
  rcases product_nonzero a b c d hab hcd with h₀ | h₁ | h₂
  · exact h₀ (congrFun hvec 0)
  · exact h₁ (congrFun hvec 1)
  · exact h₂ (congrFun hvec 2)

/-- Elimination uses no division, even in characteristics two and three. -/
theorem eliminate_k (c k r : F) (hk : 3 * k = 5 * c ^ 2 + 2 * c - 1)
    (he : 8 * c ^ 3 + 18 * c ^ 2 + 12 * c - 6 * k - 3 * c * r + 6 - 6 * r = 0) :
    8 * c ^ 3 + 8 * c ^ 2 + 8 * c + 8 - (3 * c + 6) * r = 0 := by
  linear_combination he + 2 * hk

#print axioms product_nonzero
#print axioms matrix_exclusion
#print axioms eliminate_k

end MF25.EighthCubic
