import ScaleReturnError

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem recover {ι : Type*} [Fintype ι] {m L : ℕ} {b B R : ℝ}
    (hb : 2 ≤ b) (hB : B ≤ b) (hR : radius b L (m+1) ≤ R)
    (a : Ω → ι → ℕ → ℕ) (bad : Fin (m+2) → Set Ω) (hmono : ∀ x i, Monotone (a x i))
    (hint : Integrable (fun x => ((∑ i, a x i (m+1) : ℕ) : ℝ)) μ)
    (havg : (∫ x, ((∑ i, a x i (m+1) : ℕ) : ℝ) ∂μ) ≤ (m : ℝ) + 1/2)
    (hbad : ∀ i, μ.real (bad i) < 1 / (2 * (m + 1 : ℝ) * (m + 2)))
    {Candidate : Type*} (cost : Candidate → ℕ) (holds : Candidate → Prop)
    (build : ∀ x, (∀ i, x ∉ bad i) → ∀ j ≤ m, (∀ i, a x i j = a x i (j+1)) →
      (∑ i, a x i j) ≤ m →
      b ≤ radius b L j → 2 * radius b L j ≤ radius b L (j+1) →
      radius b L (j+1) ≤ R → B / radius b L (j+1) ≤ 1 / radius b L j ^ L →
      ∃ w, holds w ∧ cost w = ∑ i, a x i j) :
    ∃ w, holds w ∧ cost w ≤ m := by
  obtain ⟨x,hx,j,hj,hstable,hd⟩ := shared_plateau a bad hmono hint havg hbad
  have hjR := (radius_mono hb L (show j+1 ≤ m+1 by omega)).trans hR
  obtain ⟨w,hw,he⟩ := build x hx j hj hstable hd
    (radius_base hb _ _) (radius_double hb _ _) hjR (tail_small hb hB L j)
  exact ⟨w,hw,he.le.trans hd⟩

end ScaleReturn
