module

public import StructureCompetition.MomentComparison.Physical

/-! Every conic sum is a second moment of a probability law, and conversely. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

lemma atom_scale (x : E) (a : ℝ) : atom (a • x) = a^2 • atom x := by
  apply Subtype.ext
  ext y
  change outer (a • x) y = a^2 • outer x y
  rw [outer_apply,outer_apply,real_inner_smul_left,smul_smul,smul_smul]
  congr 1
  ring

@[simp] lemma atom_zero : atom (0:E) = 0 := by
  simpa only [zero_smul,zero_pow (by decide : 2 ≠ 0)] using atom_scale (0:E) 0

namespace Cone

variable (K : Cone E) [Nontrivial E]

theorem carrier_zero : (0:E) ∈ K.carrier := by
  obtain ⟨x,hx,_⟩ := K.worst
  obtain ⟨v,hv,_⟩ := K.direction hx
  simpa using K.smul 0 hv

theorem moments_samples {Z : Sym E} (hz : Z ∈ K.moments) :
    ∃ (n : ℕ) (u : Fin n → E) (w : Fin n → ℝ), (∀ i, u i ∈ K.carrier) ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ second w u = Z := by
  obtain ⟨n,u,_,hu,rfl⟩ := K.finite_moments hz
  by_cases hn : n = 0
  · subst n
    exact ⟨1,fun _ => 0,fun _ => 1,fun _ => K.carrier_zero,by simp,by simp,by simp [second]⟩
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  refine ⟨n,fun i => Real.sqrt n • u i,fun _ => (n:ℝ)⁻¹,fun i => K.smul _ (hu i),
    fun i => by positivity,?_,?_⟩
  · simp [h]
  exact Finset.sum_congr rfl fun i _ => by
    rw [atom_scale,Real.sq_sqrt (by positivity),inv_smul_smul₀ h]

variable [MeasurableSpace E] [BorelSpace E]

theorem moments_probability {Z : Sym E} : Z ∈ K.moments ↔
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ K.carrier) ∧
      Integrable (fun x => ‖x‖^2) μ ∧ expectation2 μ (fun x => x) = Z := by
  constructor
  · intro hz
    obtain ⟨n,u,w,hu,hw,hs,rfl⟩ := K.moments_samples hz
    refine ⟨law w u,probability_law hw hs u,law_supported w hu,law_integrable _ _ _,?_⟩
    exact law_integral hw u atom
  rintro ⟨μ,_,hk,h2,rfl⟩
  exact moment_mem (U := fun x => x) continuous_id.aestronglyMeasurable h2 hk

end Cone

end

end StructureCompetition.MomentComparison
