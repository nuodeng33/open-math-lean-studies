module
public import Pentagon
@[expose] public section

/-! The physical one-row L=4 lower bound before adding the extra grid
mass. The argument only uses a lower bound for inactivity, not an
unverified polygon area formula. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {v : ℝ≥0}

theorem mass_bound (hv : v ≠ 0) :
    2 ≤ (hiddenLaw v).real (crossing P₀ P₁) +
      (hiddenLaw v).real (crossing P₁ P₂) +
      (hiddenLaw v).real (crossing P₂ P₃) +
      (hiddenLaw v).real (crossing P₃ P₄) +
      (hiddenLaw v).real (crossing P₄ P₀) +
      2*(hiddenLaw v).real (inactive 4) + 2*(hiddenLaw v).real (inactive 4) := by
  have hi {F : Set Hidden} (hF : MeasurableSet F) :
      Integrable (F.indicator (fun _ => (1:ℝ))) (hiddenLaw v) :=
    (integrable_const _).indicator hF
  have b0 := (hi (crossing_m P₀ P₁))
  have b1 := b0.add (hi (crossing_m P₁ P₂))
  have b2 := b1.add (hi (crossing_m P₂ P₃))
  have b3 := b2.add (hi (crossing_m P₃ P₄))
  have b4 := b3.add (hi (crossing_m P₄ P₀))
  have b5 := b4.add ((hi (inactive_m 4)).const_mul 2)
  have b6 := b5.add ((hi opp_m).const_mul 2)
  have h := integral_mono_ae (integrable_const (μ := hiddenLaw v) (2:ℝ))
    b6 (by
      filter_upwards [no_gate_zero hv P₀,
        no_gate_zero hv P₁,
        no_gate_zero hv P₂,
        no_gate_zero hv P₃,
        no_gate_zero hv P₄]
        with u h0 h1 h2 h3 h4
      exact pentagon_bound u h0 h1 h2 h3 h4)
  rw [integral_add' b5 ((hi opp_m).const_mul 2),
    integral_add' b4 ((hi (inactive_m 4)).const_mul 2),
    integral_add' b3 (hi (crossing_m P₄ P₀)),
    integral_add' b2 (hi (crossing_m P₃ P₄)),
    integral_add' b1 (hi (crossing_m P₂ P₃)),
    integral_add' b0 (hi (crossing_m P₁ P₂)),
    integral_const_mul,integral_const_mul,integral_indicator_const (1:ℝ) opp_m,
    integral_indicator_const (1:ℝ) (inactive_m 4),opp_probability hv,
    integral_indicator_const (1:ℝ) (crossing_m P₀ P₁),
    integral_indicator_const (1:ℝ) (crossing_m P₁ P₂),
    integral_indicator_const (1:ℝ) (crossing_m P₂ P₃),
    integral_indicator_const (1:ℝ) (crossing_m P₃ P₄),
    integral_indicator_const (1:ℝ) (crossing_m P₄ P₀),integral_const,
    probReal_univ,one_smul] at h
  simpa only [smul_eq_mul,mul_one] using h

theorem inactive_lower (hv : v ≠ 0) :
    AngleCert.d ≤ (hiddenLaw v).real (inactive 4) := by
  have h := mass_bound hv
  rw [crossing_prob (x := P₀) (y := P₁) hv (by norm_num [Δ,ip,P₀,P₁]) (by norm_num [ip,P₀,P₁]),
    crossing_prob (x := P₁) (y := P₂) hv (by norm_num [Δ,ip,P₁,P₂]) (by norm_num [ip,P₁,P₂]),
    crossing_prob (x := P₂) (y := P₃) hv (by norm_num [Δ,ip,P₂,P₃]) (by norm_num [ip,P₂,P₃]),
    crossing_prob (x := P₃) (y := P₄) hv (by norm_num [Δ,ip,P₃,P₄]) (by norm_num [ip,P₃,P₄]),
    crossing_prob (x := P₄) (y := P₀) hv (by norm_num [Δ,ip,P₄,P₀]) (by norm_num [ip,P₄,P₀])] at h
  unfold AngleCert.d
  norm_num [Δ,ip,P₀,P₁,P₂,P₃,P₄] at h ⊢
  field_simp at h ⊢
  linarith only [h]

theorem baseline_lower (hv : v ≠ 0) :
    (38721739:ℝ)/100000000 ≤ (rowLaw v).real (baseline 4) := by
  rw [baseline_measure hv]
  have h : (hiddenLaw v).real (inactive 4) ≤ 1 := by
    simpa using measureReal_mono (μ := hiddenLaw v) (subset_univ (inactive 4))
  have hh := mul_le_mul_of_nonneg_left AngleCert.e_lower (sub_nonneg.mpr h)
  linarith only [hh,AngleCert.d_lower.trans (inactive_lower hv)]

#print axioms inactive_lower
#print axioms baseline_lower
end MAIS.CoinLine.Mixed.Geometry
