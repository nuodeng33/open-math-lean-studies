import ShortSpanCost
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace ShortSpan

variable {I R : Type*} [Fintype R] {N : ℕ}

noncomputable def integralPart (y : R → I → ℤ) (c : R → ℚ) : I → ℤ :=
  ∑ j, ⌊c j⌋ • y j

theorem lift_integral (y : R → I → ℤ) (c : R → ℚ) :
    lift (integralPart y c) = ∑ j, (⌊c j⌋ : ℚ) • lift (y j) := by
  ext i
  simp [lift, integralPart, Finset.sum_apply]

theorem lift_remainder {y : R → I → ℤ} {c : R → ℚ} {x : I → ℤ}
    (he : ∑ j, c j • lift (y j) = lift x) :
    lift (x - integralPart y c) = ∑ j, Int.fract (c j) • lift (y j) := by
  have hd : lift (x - integralPart y c) = lift x - lift (integralPart y c) := by
    ext; simp [lift]
  rw [hd, lift_integral, ← he, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [← sub_smul, Int.self_sub_floor]

theorem remainder_bound {y : R → I → ℤ} {c : R → ℚ} {x : I → ℤ}
    (he : ∑ j, c j • lift (y j) = lift x)
    (hy : ∀ j, limited N (y j)) :
    limited (Fintype.card R * N) (x - integralPart y c) := by
  intro i
  suffices |lift (x - integralPart y c) i| ≤ ((Fintype.card R * N : ℕ) : ℚ) by
    unfold lift at this
    exact_mod_cast this
  rw [lift_remainder he, Finset.sum_apply]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ : R, (N : ℚ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
      have hq : |lift (y j) i| ≤ (N : ℚ) := by
        unfold lift
        exact_mod_cast hy j i
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le) hq
    _ = _ := by simp

end ShortSpan
