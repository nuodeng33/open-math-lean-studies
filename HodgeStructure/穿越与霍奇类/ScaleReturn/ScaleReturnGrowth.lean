import ScaleReturnCritical

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

noncomputable def reach (C : ℝ) (a : ℕ) (u : ℝ) :=
  Real.exp (Real.exp (C * (u + 2) ^ a))

def Slow (cost : ℝ → ℝ) : Prop :=
  ∀ (C : ℝ), 0 < C → ∀ (a : ℕ) (r : ℝ), ∃ R ≥ r, reach C a (cost R) ≤ R

theorem reach_mono {x y C : ℝ} (hc : 0 < C) (hx : 0 ≤ x) (he : x ≤ y) (a : ℕ) :
    reach C a x ≤ reach C a y := by
  unfold reach
  rw [Real.exp_le_exp,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ x+2) (by linarith) a) hc.le

theorem bounded_slow {cost : ℝ → ℝ} (hc : ∀ R, 0 ≤ cost R) {D : ℝ}
    (hu : ∀ R, cost R ≤ D) : Slow cost := by
  intro C hp a r
  let R := max r (reach C a D)
  exact ⟨R,le_max_left _ _,(reach_mono hp (hc R) (hu R) a).trans (le_max_right _ _)⟩

end ScaleReturn
