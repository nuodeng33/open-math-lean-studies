import ScaleReturnPartition

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem shared_plateau {ι : Type*} [Fintype ι] {m : ℕ} (a : Ω → ι → ℕ → ℕ)
    (bad : Fin (m+2) → Set Ω) (hmono : ∀ x i, Monotone (a x i))
    (hint : Integrable (fun x => ((∑ i, a x i (m+1) : ℕ) : ℝ)) μ)
    (havg : (∫ x, ((∑ i, a x i (m+1) : ℕ) : ℝ) ∂μ) ≤ (m : ℝ) + 1/2)
    (hbad : ∀ i, μ.real (bad i) < 1 / (2 * (m + 1 : ℝ) * (m + 2))) :
    ∃ x, (∀ i, x ∉ bad i) ∧ ∃ j ≤ m, (∀ i, a x i j = a x i (j+1)) ∧
      (∑ i, a x i j) ≤ m := by
  obtain ⟨x,hx,j,hj,he,hd⟩ :=
    two_scales (fun x l => ∑ i, a x i l) bad (fun x => total_mono _ (hmono x)) hint havg hbad
  exact ⟨x,hx,j,hj,component_plateau _ (hmono x) he,hd⟩

end ScaleReturn
