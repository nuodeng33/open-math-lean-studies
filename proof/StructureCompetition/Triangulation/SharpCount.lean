module

public import StructureCompetition.Triangulation.ExactCover

/-! STABLE-CORE, Theorem 2. The last refinement needs exactly r distinct closed outputs for both rules. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

open Intrinsic

def ExactLast {P : Type} [TopologicalSpace P] {d : ℕ} (f : P → V d) (r : ℕ) :=
  let K := Metric.sphere (0 : V d) 1
  glaeserIter f d = stableCore f ∧
  LeastCover (fun c : ConnectedComponents (glaeserIter f d) =>
    f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) K r ∧
  LeastCover (fun c => f '' stableComponentSet f c) K r ∧
  LeastCover (fun c => f '' componentSet f c) K r

theorem last_step {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {f : s → V d}
    (hg : Semi (fun z => z ∈ Diagram (Subtype.val : s → E) f))
    (h : Coverage s f r) : ExactLast f r := by
  let K := Metric.sphere (0 : V d) 1
  have hk : IsCompact K := isCompact_sphere _ _
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hn : K.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨_,_,proper,surj,_,low,_,hm,hq⟩ := h
  let _ : Nonempty s := ⟨(surj 0).choose⟩
  have he : IsEmbedding (Subtype.val : s → E) := IsEmbedding.subtypeVal
  have hdim := (realized (range_nonempty f).closure).le_rank
  rw [show Module.finrank ℝ (V d) = d from finrank_euclideanSpace_fin] at hdim
  have eq : glaeserIter f d = stableCore f :=
    Subset.antisymm ((glaeserIter_antitone f hdim).trans
      (stabilization he hg).2.symm.subset) (stableCore_subset_glaeserIter f d)
  let _ := stable_finite he hg
  let _ := stable_nonempty he proper.continuous hg
  let _ := robust_finite he hg
  let _ := robust_nonempty he proper.continuous hg
  have m : LeastCover (fun c => f '' stableComponentSet f c) K r :=
    least_cover hk hn (fun i => (stableComponentSet_nonempty f i).image f) hr hm
      (fun j p q => (low j p q).2.1)
  refine ⟨eq,?_,m,least_cover hk hn (fun i => (componentSet_nonempty f i).image f) hr hq
    (fun j p q => (low j p q).2.2)⟩
  rw [eq]
  exact m

theorem sharp_count (d r : ℕ) (h : d = 1 ∧ r = 2 ∨ 2 ≤ d ∧ 2 ≤ r) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (s : Set E) (π : E →ₗ[ℝ] V d),
      Semi (fun z => z ∈ s) ∧
      Semi (fun z => z ∈ Diagram (Subtype.val : s → E) (fun p => π p.val)) ∧
      Coverage s (fun p => π p.val) r ∧ ExactLast (fun p : s => π p.val) r := by
  obtain ⟨E,g,t,fd,s,π,hs,hg,hc⟩ := sharp_projection d r h
  exact ⟨E,g,t,fd,s,π,hs,hg,hc,last_step (by omega) (by omega) hg hc⟩

end
end StructureCompetition.Triangulation
