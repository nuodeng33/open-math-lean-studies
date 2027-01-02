import ScaleReturnVolume

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

open Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem volume_cover {n : ℕ} (U : Set Ω) (V : Fin n → Set Ω) (hU : U ⊆ ⋃ i, V i)
    {D r u : ℝ}
    (hc : (n:ℝ) ≤ Real.exp (u + D * r))
    (hv : ∀ i, μ.real (V i) ≤ Real.exp (-(D + 1)*r)) :
    μ.real U ≤ Real.exp (u-r) := by
  have h₁ := (measureReal_mono (μ := μ) hU).trans (measureReal_iUnion_fintype_le V)
  have h₂ := Finset.sum_le_card_nsmul Finset.univ (fun i => μ.real (V i))
    (Real.exp (-(D+1)*r)) (fun i _ => hv i)
  rw [Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] at h₂
  apply (h₁.trans h₂).trans
  apply (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans
  rw [←Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end ScaleReturn
