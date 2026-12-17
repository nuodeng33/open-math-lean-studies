module

public import MAISO6ReadOp

@[expose] public section

/-! Interpolate the small-box estimate against the trivial bound. This
retains every power strictly below p³/2, which suffices to compare λ. -/
namespace MAIS.O6
noncomputable section
open MeasureTheory Metric Module Set
open scoped ENNReal
variable {α : ℝ}

theorem truncate_mul {x M C y : ℝ≥0∞} (ha : 0 < α) (ha' : α < 1)
    (hm : x ≤ M) (hy : x ≤ C * y) : x ≤ (M+C) * y^α := by
  rcases le_total y 1 with h|h
  · have hk := ENNReal.rpow_le_rpow_of_exponent_ge h ha'.le
    rw [ENNReal.rpow_one] at hk
    exact hy.trans (mul_le_mul le_add_self hk bot_le bot_le)
  · have hk := ENNReal.rpow_le_rpow h ha.le
    rw [ENNReal.one_rpow] at hk
    exact hm.trans (by simpa only [mul_one] using mul_le_mul (show M ≤ M+C from le_self_add) hk bot_le bot_le)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure]

theorem box_mass (ha : 0 < α) (ha' : α < 1) (A : E →ₗ[ℝ] E) (x : E)
    {R ρ : ℝ} (hR : 0 < R) (S : Set E) (hS : S ⊆ A ⁻¹' ball x R) :
    (∫⁻ t in ball 0 ρ, S.indicator 1 t ∂ν) ≤
      (ν (ball 0 ρ) + ν (ball 0 1)) * ENNReal.ofReal ((R^finrank ℝ E)^α) *
        invpow α (LinearMap.det A) := by
  let a := ENNReal.ofReal (R^finrank ℝ E)
  let b := ENNReal.ofReal |LinearMap.det A|
  have ht := lintegral_indicator_one_le (μ:=ν.restrict (ball 0 ρ)) S
  have hb : (ν.restrict (ball 0 ρ)) S ≤ ν (ball 0 1) * (a*b⁻¹) := by
    by_cases hd : LinearMap.det A = 0
    · have hn := (Measure.measure_pos_of_mem_nhds ν (ball_mem_nhds 0 one_pos)).ne'
      have hne : a ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hR _)).ne'
      simp [b,hd,ENNReal.mul_top hne,ENNReal.mul_top hn]
    refine (Measure.restrict_le_self S).trans ((measure_mono hS).trans ?_)
    rw [Measure.addHaar_preimage_linearMap ν hd,Measure.addHaar_ball_of_pos ν x hR,
      abs_inv,ENNReal.ofReal_inv_of_pos (abs_pos.mpr hd)]
    unfold a b
    exact le_of_eq (by ac_rfl)
  have hm : (ν.restrict (ball 0 ρ)) S ≤ ν (ball 0 ρ) := by
    exact (measure_mono (subset_univ S)).trans_eq (Measure.restrict_apply_univ _)
  have h := truncate_mul ha ha' hm hb
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le,ENNReal.inv_rpow,←ENNReal.rpow_neg,
    ←mul_assoc] at h
  rw [←ENNReal.ofReal_rpow_of_nonneg (pow_pos hR _).le ha.le]
  exact ht.trans h

variable {p : ℕ} [NeZero p]
theorem probe_power {ε : ℝ} (he : 0 < ε) :
    (((2*(p:ℝ)*√ε)^finrank ℝ (Probe p))^α : ℝ) =
      (2*(p:ℝ))^((p:ℝ)^3 * α) * ε^((p:ℝ)^3/2 * α) := by
  have hn : finrank ℝ (Probe p) = p^3 := by
    simp [Probe,Coord]
    ring
  have hp : 0 < (p:ℝ) := by exact_mod_cast (NeZero.pos p)
  rw [hn,← Real.rpow_natCast_mul (by positivity),Nat.cast_pow,Real.mul_rpow
    (by positivity) (by positivity),Real.sqrt_eq_rpow,←Real.rpow_mul he.le]
  ring_nf

#print axioms box_mass
#print axioms probe_power
end
end MAIS.O6
