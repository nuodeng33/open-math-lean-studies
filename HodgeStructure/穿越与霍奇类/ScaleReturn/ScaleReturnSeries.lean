import ScaleReturnCover

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

open Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem series {bad : ℕ → Set Ω}
    (he : ∀ᶠ n : ℕ in atTop, μ.real (bad n) ≤ Real.exp ((n:ℝ) * (-1/2))) :
    (∑' n, μ (bad n)) ≠ ∞ := by
  have hs : Summable (fun n => μ.real (bad n)) := by
    have ht : Summable (fun n : ℕ => Real.exp (-1/2) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
    apply Summable.of_norm_bounded_eventually ht
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [he] with n hn
    rwa [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,←Real.exp_natCast_mul]
  have hx := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) hs
  have hy : (∑' n, μ (bad n)) = ENNReal.ofReal (∑' n, μ.real (bad n)) := by
    rw [hx]
    exact tsum_congr (fun n => (ofReal_measureReal (measure_ne_top μ (bad n))).symm)
  rw [hy]
  exact ENNReal.ofReal_ne_top

theorem summable_cover (bad : ℕ → Set Ω) {a : ℕ} {C D : ℝ}
    (hc : ∀ᶠ m : ℕ in atTop, ∃ (n : ℕ) (V : Fin n → Set Ω),
      bad m ⊆ ⋃ i, V i ∧
      (n:ℝ) ≤ Real.exp (C * ((m:ℝ)+2)^a + D * magnify a m) ∧
      ∀ i, μ.real (V i) ≤ Real.exp (-(D+1) * magnify a m)) :
    (∑' m, μ (bad m)) ≠ ∞ := by
  apply series
  filter_upwards [hc,exponential_margin a C] with m he hm
  obtain ⟨n,V,hu,hn,hv⟩ := he
  exact (volume_cover _ V hu hn hv).trans (Real.exp_le_exp.mpr hm)

end ScaleReturn
