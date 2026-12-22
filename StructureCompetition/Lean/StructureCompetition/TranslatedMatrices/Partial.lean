module

public import StructureCompetition.TranslatedMatrices.Aggregate

/-! An integrable bound and a common starting time pass to every restricted integral. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

def Uniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → Mat n) (κ : ℝ) :=
  ∃ C : Ω → ℝ, Integrable C μ ∧ (∀ᵐ w ∂μ, 0 ≤ C w) ∧
    ∃ t₀ : ℝ, ∀ᵐ w ∂μ, ∀ t ≥ t₀, ∀ x : Vec n,
      -(C w / t^κ)*(x ⬝ᵥ x) ≤ quad (shift (A w) t) x

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Mat n} {κ : ℝ}

lemma Uniform.restrict (h : Uniform μ A κ) (S : Set Ω) : Uniform (μ.restrict S) A κ := by
  obtain ⟨C,hc,hn,t₀,ht⟩ := h
  exact ⟨C,hc.integrableOn,(ae_mono Measure.restrict_le_self) hn,t₀,
    (ae_mono Measure.restrict_le_self) ht⟩

theorem aggregate_lower (h : Entries μ A) (hb : Uniform μ A κ) :
    Lower (aggregate μ A) κ := by
  obtain ⟨C,hc,hn,t₀,ht⟩ := hb
  refine ⟨∫ w, C w ∂μ,integral_nonneg_of_ae hn,?_⟩
  filter_upwards [eventually_ge_atTop t₀] with t he
  intro x
  let y := (move n t)ᵀ *ᵥ x
  let k := -((t^κ)⁻¹)*(x ⬝ᵥ x)
  have hh : ∀ᵐ w ∂μ, C w*k ≤ pair (A w) y y := by
    filter_upwards [ht] with w hw
    have h' := hw t he x
    rw [quad,pair_shift] at h'
    refine le_trans (le_of_eq ?_) h'
    unfold k
    ring
  have hh' := integral_mono_ae (hc.mul_const k) (h.test y y) hh
  rw [integral_mul_const,aggregate_pair h] at hh'
  rw [quad,pair_shift]
  refine le_trans (le_of_eq ?_) hh'
  unfold k
  ring

theorem partial_conclusions (hp : 0 < κ) (h : Entries μ A) (hs : ∀ᵐ w ∂μ, (A w).IsSymm)
    (hb : Uniform μ A κ) (S : Set Ω) (hS : MeasurableSet S) :
    Conclusions (aggregate (μ.restrict S) A) (aggregate μ A) κ := by
  rw [← aggregate_split h hS]
  exact summand (aggregate_symm ((ae_mono Measure.restrict_le_self) hs))
    (aggregate_lower (h.restrict _) (hb.restrict _))
    (aggregate_lower (h.restrict _) (hb.restrict _)) hp

end

end StructureCompetition.TranslatedMatrices
