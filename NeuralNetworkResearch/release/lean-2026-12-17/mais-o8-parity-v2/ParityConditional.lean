import ParityNull
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Set Filter MeasureTheory
open scoped Topology

theorem narrow_ae {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) (hb : η < rate/4)
    (hl : LowerInput η rate) :
    ∀ᵐ S : State ∂volume, Reverses (fun n => Z η n S) →
      Tendsto (fun n => a (Z η n S)) atTop (𝓝 0) ∧
      ∃ U, Tendsto (fun n => u (Z η n S)) atTop (𝓝 U) ∧
        1/((256:ℝ)*L^2) < limitQ η U - 1 ∧ limitQ η U - 1 < 1 ∧
        Alternates (fun n => Z η n S) := by
  filter_upwards [clean_readouts η,hl,no_fast_live he he'] with S ha hL hn
  intro hr
  obtain ⟨hz,U,hu,hq⟩ := hL hr
  have hi := physical_motion η S
  have ht : 1/((256:ℝ)*L^2) < rate/8 := by
    rw [rate,capacity_eq]
    norm_num [L]
  have hlo : rate/8 ≤ limitQ η U - 1 := by
    by_contra! h
    have hc : |limitQ η U - 1| < rate/8 := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact hn U hz hu (by linarith [rate_le]) (fast_of_limit he he' hb.le rate_le hi ha hr hz hu hc)
  have hhi := curvature_upper he hi ha hz hu
  exact ⟨hz,U,hu,ht.trans_le hlo,by linarith,alternates_of_limit he he' hi ha hr hz hu
    (by linarith) hhi⟩

theorem sign_of_lower {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) (hb : η < rate/4)
    (hl : LowerInput η rate) : SignInput η := by
  filter_upwards [narrow_ae he he' hb hl] with S h hr
  obtain ⟨_,U,_,_,_,halt⟩ := h hr
  exact halt

theorem limits_of_lower {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) (hb : η < rate/4)
    (hl : LowerInput η rate) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun k => q η σ (2*k)) atTop (𝓝 (limitMass η σ 0)) ∧
    Tendsto (fun k => q η σ (2*k+1)) atTop (𝓝 (limitMass η σ 1)) :=
  limits_of_sign he he' (sign_of_lower he he' hb hl) hσ

theorem admissible_positive : 0 < min ηA (rate/4) :=
  lt_min (by norm_num [ηA]) (div_pos rate_pos (by norm_num))

end MAIS.CoinLine.Parity
