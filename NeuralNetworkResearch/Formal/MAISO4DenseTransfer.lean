import MAISSparseUniform
import Mathlib.Tactic.NormNum

/-!
Finite-sparsity transfer for the dense four-column trial in MAIS-O4.
The dense loss inputs come from separately identified classical lemmas.
-/

open MeasureTheory Set

namespace MAIS.O4DenseTransfer

private theorem one_sub_cube_ge {s : ℝ} (hs' : s ≤ 1) :
    1 - 3 * s ≤ (1 - s) ^ 3 := by
  have h := mul_nonneg (sq_nonneg s) (show 0 ≤ 3 - s by linarith)
  nlinarith only [h]

private theorem one_sub_four_ge (s : ℝ) :
    1 - 4 * s ≤ (1 - s) ^ 4 := by
  have h := mul_nonneg (sq_nonneg s) (show 0 ≤ (s - 2) ^ 2 + 2 by positivity)
  nlinarith only [h]

/-- The factor (q^3) retains the dense three-column loss. The complement
of the all-active four-column law contributes at most (4s). -/
theorem dense_four_gap {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 16000)
    {f : (Fin 3 → ℝ) → ℝ} {g : (Fin 4 → ℝ) → ℝ}
    (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x)
    (hg : Continuous g)
    (hg₁ : ∀ x ∈ Icc (0 : Fin 4 → ℝ) 1, g x ≤ 1)
    (hfdense : 1 / 12 - 272 / 1000000 ≤ ∫ x, f x ∂MAIS.SparseUniform.inputLaw 3 0)
    (hgdense : (∫ x, g x ∂MAIS.SparseUniform.inputLaw 4 0) ≤ 1073 / 12960) :
    (∫ x, g x ∂MAIS.SparseUniform.inputLaw 4 s) < ∫ x, f x ∂MAIS.SparseUniform.inputLaw 3 s := by
  have hs1 : s ≤ 1 := hs'.trans (by norm_num)
  have hq : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hfS := MAIS.SparseUniform.all_active_integral_le hs hs1 hf hf₀
  have hgS := MAIS.SparseUniform.integral_le_all_active_add_bound hs hs1 hg hg₁
  have hlower : (1 - 3 * s) * (1 / 12 - 272 / 1000000) ≤
      ∫ x, f x ∂MAIS.SparseUniform.inputLaw 3 s :=
    ((mul_le_mul_of_nonneg_right (one_sub_cube_ge hs1) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left hfdense (pow_nonneg hq 3))).trans hfS
  have hp : (1 - s) ^ 4 ≤ 1 := pow_le_one₀ hq (sub_le_self 1 hs)
  have hup : (1 - s) ^ 4 * (∫ x, g x ∂MAIS.SparseUniform.inputLaw 4 0) ≤ 1073 / 12960 :=
    (mul_le_mul_of_nonneg_left hgdense (pow_nonneg hq 4)).trans (by
      calc
        _ ≤ 1 * (1073 / 12960 : ℝ) := mul_le_mul_of_nonneg_right hp (by norm_num)
        _ = _ := one_mul _)
  have hrest := one_sub_four_ge s
  have hmargin : (1073 / 12960 : ℝ) + 4 * s < (1 - 3 * s) * (1 / 12 - 272 / 1000000) := by
    nlinarith only [hs']
  have hupper : (∫ x, g x ∂MAIS.SparseUniform.inputLaw 4 s) ≤ 1073 / 12960 + 4 * s := by
    linarith only [hgS, hup, hrest]
  exact hupper.trans_lt (hmargin.trans_le hlower)

#print axioms dense_four_gap

end MAIS.O4DenseTransfer
