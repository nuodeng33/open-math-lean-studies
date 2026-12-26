import Ch4.Projection
import Ch4.Maximum

/-! The filling tests use the compactified space family, while the
six-product degree question uses the original exact-degree outputs. -/
namespace MultiplicationBudget.DropUnion
open JointDensity Set Metric
noncomputable section

def FullCoverage : Prop :=
  closure exactOutputs = Set.univ ∧
    worst (closure exactOutputs) = 0 ∧ dSix = 32

theorem fullCoverage_iff_actual :
    FullCoverage ↔ closure (prop47Output actualUnionSpaces) = Set.univ := by
  have h : closure exactOutputs = BCScalar.encode '' closure (prop47Output actualUnionSpaces) := by
    rw [actual_wireUnion_closed_eq, actualUnionSpaces, prop47_actual_closed_dominant_output]
  constructor
  · intro hfull
    apply Set.eq_univ_of_forall
    intro v
    have hv : BCScalar.encode v ∈ closure exactOutputs := hfull.1.symm ▸ mem_univ _
    rw [h] at hv
    obtain ⟨u,hu,he⟩ := hv
    exact BCScalar.encode.injective he ▸ hu
  intro hfull
  have he : closure exactOutputs = Set.univ := by
    rw [h,hfull,Set.image_univ,Set.range_eq_univ.mpr BCScalar.encode.surjective]
  have hz : worst (closure exactOutputs) = 0 := by
    refine le_antisymm (worst_le _ _ fun y _ => ?_) (worst_nonneg _)
    have hy : y ∈ closure exactOutputs := by rw [he]; exact mem_univ _
    exact (infDist_zero_of_mem hy).le
  exact ⟨he,hz,dSix_iff_zero.mpr hz⟩

theorem fullCoverage_iff_degree : FullCoverage ↔ dSix = 32 := by
  refine ⟨fun h => h.2.2,fun h => ?_⟩
  have hz := dSix_iff_zero.mp h
  refine ⟨Set.eq_univ_of_forall ?_,hz,h⟩
  intro y
  apply (isClosed_closure.mem_iff_infDist_zero
    (charts_nonempty.mono charts_subset_exact).closure).mpr
  by_cases hn : y = 0
  · subst y
    have z := dominant_homogeneous 0 0
    simpa using z
  have hp := norm_pos_iff.mpr hn
  have hs : ‖y‖⁻¹ • y ∈ shell := by
    rw [mem_shell,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hh := le_worst (closure exactOutputs) _ hs
  rw [hz,dominant_homogeneous] at hh
  exact le_antisymm
    (nonpos_of_mul_nonpos_right hh (abs_pos.mpr (inv_ne_zero hp.ne'))) infDist_nonneg

theorem fullCoverage_iff_all_planes :
    FullCoverage ↔ ∀ x : E32, ∃ P ∈ OmegaUnion, matVec33 P x = x := by
  rw [fullCoverage_iff_actual,actualUnionSpaces,prop47_actual_closed_dominant_output]
  exact Set.eq_univ_iff_forall

#print axioms FullCoverage
#print axioms fullCoverage_iff_actual
#print axioms fullCoverage_iff_degree
#print axioms fullCoverage_iff_all_planes
end
end MultiplicationBudget.DropUnion
