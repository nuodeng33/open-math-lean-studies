import ParityGaussian

/-! Reduction of the exact scalar conclusion to stabilization and a
    comparison of two unnormalized Laplace integrals, at a fixed step. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology
namespace MAIS.CoinLine.Parity
open Mixed

def mass (A : Set State) (β : ℝ) :=
  ∫ r in unpack.symm ⁻¹' A, exp (-β * energy r)

theorem norm_mass (A : Set State) {σ : ℝ} (hσ : 0 < σ) :
    (law σ).real A = normalizer σ * mass A ((2*σ^2)⁻¹) := by
  rw [gaussian_probability hσ]
  unfold raw exponent mgf mass
  simp only [neg_div, one_div]

theorem tendsto_beta : Tendsto (fun σ : ℝ => (2*σ^2)⁻¹) (𝓝[>] 0) atTop := by
  apply tendsto_inv_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous (fun σ : ℝ => 2*σ^2) := by fun_prop
    simpa using h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    change 0 < σ at hσ
    change 0 < 2*σ^2
    positivity

def limitMass (η σ : ℝ) (δ : ℕ) := (law σ).real (phase η δ)

theorem parity_both (η : ℝ) (hs0 : settles η 0) (hs1 : settles η 1)
    {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun k => q η σ (2*k)) atTop (𝓝 (limitMass η σ 0)) ∧
    Tendsto (fun k => q η σ (2*k+1)) atTop (𝓝 (limitMass η σ 1)) :=
  ⟨parity_limit η 0 hσ hs0, parity_limit η 1 hσ hs1⟩

theorem not_convergent (η : ℝ) (hs0 : settles η 0) (hs1 : settles η 1)
    {σ : ℝ} (hσ : 0 < σ) (hne : limitMass η σ 0 ≠ limitMass η σ 1) :
    ¬ ∃ l : ℝ, Tendsto (q η σ) atTop (𝓝 l) := by
  rintro ⟨l,hl⟩
  have H (δ : ℕ) : Tendsto (fun k : ℕ => 2*k+δ) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2*k+δ by omega) tendsto_id
  obtain ⟨ha,hb⟩ := parity_both η hs0 hs1 hσ
  apply hne
  exact (tendsto_nhds_unique ha (hl.comp (H 0))).trans (tendsto_nhds_unique hb (hl.comp (H 1))).symm

theorem scalar_conclusion (η : ℝ) (hs0 : settles η 0) (hs1 : settles η 1)
    (hgap : ∀ᶠ β : ℝ in atTop, mass (minus η) β < mass (plus η) β) :
    (∀ σ, 0 < σ →
      Tendsto (fun k => q η σ (2*k)) atTop (𝓝 (limitMass η σ 0)) ∧
      Tendsto (fun k => q η σ (2*k+1)) atTop (𝓝 (limitMass η σ 1))) ∧
    (∀ᶠ σ : ℝ in 𝓝[>] 0, limitMass η σ 1 < limitMass η σ 0) ∧
    (∀ σ : ℝ, 0 < σ → ∀ᶠ s in 𝓝[≠] σ, limitMass η s 0 ≠ limitMass η s 1) ∧
    (∀ᶠ σ : ℝ in 𝓝[>] 0, ¬ ∃ l : ℝ, Tendsto (q η σ) atTop (𝓝 l)) := by
  have hs : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ ∧ limitMass η σ 1 < limitMass η σ 0 := by
    filter_upwards [self_mem_nhdsWithin, tendsto_beta.eventually hgap] with σ hσ h
    refine ⟨hσ,sub_pos.mp ?_⟩
    unfold limitMass
    rw [phase_diff, norm_mass _ hσ, norm_mass _ hσ]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left h (normalizer_pos hσ))
  refine ⟨fun _ => parity_both η hs0 hs1, hs.mono (fun _ h => h.2), ?_,
    hs.mono fun _ h => not_convergent η hs0 hs1 h.1 h.2.ne'⟩
  obtain ⟨s,hs',hg⟩ := hs.exists
  exact scale_separation (A := phase η 0) (B := phase η 1) ⟨s,hs',hg.ne'⟩

end MAIS.CoinLine.Parity
