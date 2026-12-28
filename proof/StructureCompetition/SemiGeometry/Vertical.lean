module

public import StructureCompetition.SemiGeometry.VectorSections
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Analysis.Convex.Topology

/-! Joining points vertically and along a continuous section. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [TopologicalSpace E] {S : Set (E × ℝ)} {A : Set E}

def restrictBase (S : Set (E × ℝ)) (A : Set E) := {z ∈ S | z.1 ∈ A}

lemma vertical_join (ho : ∀ x, OrdConnected (Above S x))
    {x : E} {s t : ℝ} (hx : x ∈ A) (hs : (x,s) ∈ S) (ht : (x,t) ∈ S) :
    JoinedIn (restrictBase S A) (x,s) (x,t) := by
  have h := (convex_iff_ordConnected.mpr (ho x)).isPathConnected ⟨s,hs⟩
  have hf : Continuous (fun r : ℝ => (x,r)) := continuous_const.prodMk continuous_id
  refine ((h.joinedIn _ hs _ ht).map hf.continuousOn).mono ?_
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨ha,hx⟩

theorem path_over (ho : ∀ x, OrdConnected (Above S x)) (h : IsPathConnected A)
    {f : E → ℝ} (hc : ContinuousOn f A) (hf : ∀ x ∈ A, (x,f x) ∈ S) :
    IsPathConnected (restrictBase S A) := by
  apply isPathConnected_iff.mpr
  obtain ⟨x,hx⟩ := h.nonempty
  refine ⟨⟨(x,f x),hf x hx,hx⟩,?_⟩
  rintro ⟨u,s⟩ ⟨hs,hu⟩ ⟨v,t⟩ ⟨ht,hv⟩
  have h₁ := vertical_join ho (A := A) (x := u) hu hs (hf _ hu)
  have h₂ := vertical_join ho (A := A) (x := v) hv (hf _ hv) ht
  have hg : ContinuousOn (fun y => (y,f y)) A := continuousOn_id.prodMk hc
  refine h₁.trans (JoinedIn.trans ?_ h₂)
  refine ((h.joinedIn u hu v hv).map hg).mono ?_
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨hf y hy,hy⟩

omit [TopologicalSpace E] in
lemma over_proj (S : Set (E × ℝ)) : restrictBase S (Prod.fst '' S) = S :=
  Subset.antisymm (fun _ h => h.1) (fun _ h => ⟨h,mem_image_of_mem _ h⟩)

end

end StructureCompetition.SemiGeometry
