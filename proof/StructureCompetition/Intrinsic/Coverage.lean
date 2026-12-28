module

public import StructureCompetition.Intrinsic.Wedge

/-! A single formulation of the full refinement test, including dimension one. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open RealProjection SemiGeometry
noncomputable section

theorem aux_metric (n : ℕ) : (auxGroup n).toMetricSpace = instMetricSpaceAuxSpace n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change @Prod.metricSpaceMax ℝ _ (auxGroup n).toMetricSpace _ =
      @Prod.metricSpaceMax ℝ _ (instMetricSpaceAuxSpace n) _
    rw [ih]

def Coverage {E : Type*} [TopologicalSpace E] {d : ℕ} (s : Set E)
    (f : s → V d) (r : ℕ) :=
  let K := Metric.sphere (0 : V d) 1
  IsClosed s ∧ IsConnected s ∧ IsProperMap f ∧ Function.Surjective f ∧
  (∀ j < d, ∃ c : ConnectedComponents (glaeserIter f j),
    K ⊆ closure (f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})))) ∧
  (∀ k, 1 ≤ k → k < r →
    0 < W (fun c : ConnectedComponents (glaeserIter f d) =>
      f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) K k ∧
    0 < W_M f K k ∧ 0 < W_R f K k) ∧
  (W (fun c : ConnectedComponents (glaeserIter f d) =>
    f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) K r = 0 ∧
   W_M f K r = 0 ∧ W_R f K r = 0)

theorem first_coverage : Coverage (stepASet 0) (stepAProj 0) 2 := by
  obtain ⟨hc,hx,hp,hs,⟨hm₁,hm₂⟩,hr₁,hr₂⟩ := theorem2_sharpness_coverage_dim1
  have he : glaeserIter (stepAProj 0) 1 = stableCore (stepAProj 0) :=
    (glaeserIter_one _).trans (stepA0_glaeser_loci.1.trans stepA0_glaeser_loci.2.2.symm)
  refine ⟨hc,hx,hp,hs,?_,?_,?_,hm₂,hr₂⟩
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    rw [glaeserIter_zero]
    let : ConnectedSpace (stepASet 0) := isConnected_iff_connectedSpace.mp hx
    let : ConnectedSpace (Set.univ : Set (stepASet 0)) :=
      isConnected_iff_connectedSpace.mp isConnected_univ
    let p : stepASet 0 := ⟨_,stepAMark_mem 0⟩
    refine ⟨ConnectedComponents.mk ⟨p,Set.mem_univ _⟩,?_⟩
    intro y _
    obtain ⟨u,rfl⟩ := hs y
    exact subset_closure ⟨u,⟨⟨u,Set.mem_univ _⟩,Subsingleton.elim _ _,rfl⟩,rfl⟩
  · intro k hk hkr
    obtain rfl : k = 1 := by omega
    rw [he]
    exact ⟨hm₁,hm₁,hr₁⟩
  rw [he]
  exact hm₂

end
end StructureCompetition.Intrinsic
