import ScaleReturnAverage

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem shared_projection {m : ℕ} (N : Ω → ℕ) (bad : Fin (m+2) → Set Ω)
    (hint : Integrable (fun x => (N x : ℝ)) μ)
    (havg : (∫ x, (N x : ℝ) ∂μ) ≤ (m : ℝ) + 1/2)
    (hbad : ∀ i, μ.real (bad i) < 1 / (2 * (m + 1 : ℝ) * (m + 2))) :
    ∃ x, N x ≤ m ∧ ∀ i, x ∉ bad i := by
  have hu := measureReal_iUnion_fintype_le (μ := μ) bad
  have hv : (∑ i, μ.real (bad i)) <
      ∑ _i : Fin (m+2), 1 / (2 * (m+1 : ℝ) * (m+2)) := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hbad i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  push_cast at hv
  have hw := mul_lt_mul_of_pos_left (hu.trans_lt hv) (by positivity : 0 < (m : ℝ) + 1)
  have he : ((m:ℝ)+1) * ((m+2) * (1 / (2 * (m+1) * (m+2)))) = 1/2 := by
    field_simp
  rw [he] at hw
  obtain ⟨x,hx,hm⟩ := choose_avoiding N (⋃ i, bad i) m hint (by linarith)
  exact ⟨x,hx,fun i hie => hm (mem_iUnion.mpr ⟨i,hie⟩)⟩

end ScaleReturn
