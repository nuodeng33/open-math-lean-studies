module

public import StructureCompetition.MomentComparison.Laws

/-! Optimal sampling over arbitrary probability measures, with an explicit finite optimizer. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E]
variable {p : E}

namespace Cone

variable (K : Cone E)

theorem sampling_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → E} (hp : ‖p‖ = 1) (ha : AEStronglyMeasurable U μ)
    (h2 : Integrable (fun x => ‖U x‖^2) μ) (hk : ∀ᵐ x ∂μ, U x ∈ K.carrier)
    (hm : ∫ x, U x ∂μ = p) : K.gaugeAt p^2 ≤ ∫ x, ‖U x‖^2 ∂μ := by
  have hd := moment_dominates ha h2
  rw [hm] at hd
  exact (K.gauge_lower hp (moment_mem ha h2 hk) hd).trans_eq (moment_trace ha h2)

variable [MeasurableSpace E] [BorelSpace E]

def energies (S : Set E) (p : E) :=
  {z : ℝ | ∃ μ : Measure E, IsProbabilityMeasure μ ∧
    (∀ᵐ x ∂μ, x ∈ S) ∧ Integrable (fun x => ‖x‖^2) μ ∧
    ∫ x, x ∂μ = p ∧ ∫ x, ‖x‖^2 ∂μ = z}

omit [Nontrivial E] in
lemma energies_of_mixture {S : Set E} {a : ℝ} {n : ℕ} {u : Fin n → E} {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hu : ∀ i, u i ∈ S) (hr : ∀ i, ‖u i‖ = a) (hm : ∑ i, w i • u i = p) :
    a^2 ∈ energies S p := by
  refine ⟨law w u,probability_law hw hs u,law_supported w hu,law_integrable _ _ _,?_,?_⟩
  · exact (law_integral hw u (fun x => x)).trans hm
  · rw [law_integral hw u (fun x => ‖x‖^2)]
    simp only [hr,smul_eq_mul,← Finset.sum_mul,hs,one_mul]

theorem sampling_minimum (hp : ‖p‖ = 1) :
    IsLeast (energies K.carrier p) (K.gaugeAt p^2) := by
  constructor
  · obtain ⟨n,u,w,_,hu,hw,hs,he⟩ := K.gauge_mixture hp
    refine energies_of_mixture hw hs (u := fun i => K.gaugeAt p • u i)
      (fun i => K.smul _ (hu i).1) (fun i => ?_) ?_
    · rw [norm_smul,(hu i).2,mul_one,Real.norm_of_nonneg (K.gauge_pos_unit hp).le]
    simp_rw [smul_comm (w _) (K.gaugeAt p),← Finset.smul_sum,he,smul_inv_smul₀ (K.gauge_pos_unit hp).ne']
  rintro _ ⟨μ,hμ,hk,h2,hm,rfl⟩
  exact K.sampling_lower (U := fun x => x) hp continuous_id.aestronglyMeasurable h2 hk hm

end Cone

end

end StructureCompetition.MomentComparison
