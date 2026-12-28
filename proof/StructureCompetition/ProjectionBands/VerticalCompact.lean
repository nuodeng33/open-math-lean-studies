module

public import StructureCompetition.ProjectionBands.VerticalPair

/-! The closed interpolating graph is a finite union of compact images. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Triangulation
open scoped Classical
noncomputable section

namespace Vertical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {K : Set E} {u v : Fin (n+1) → E → ℝ}

def track (u : Fin (n+1) → E → ℝ) (i j : Fin (n+1)) (z : E × ℝ) :=
  mix (u i z.1) (u j z.1) z.2

def panel (u v : Fin (n+1) → E → ℝ) (i j : Fin (n+1)) (z : E × ℝ) :=
  ((z.1,track u i j z),track v i j z)

def relation (K : Set E) (u v : Fin (n+1) → E → ℝ) : Set ((E × ℝ) × ℝ) :=
  {z | z.1.1 ∈ K ∧ Match (fun i => u i z.1.1) (fun i => v i z.1.1) z.1.2 z.2}

lemma track_cont (hu : Walls K u) (i j : Fin (n+1)) :
    ContinuousOn (track u i j) (K ×ˢ Icc (0:ℝ) 1) := by
  have h (k) : ContinuousOn (fun z : E × ℝ => u k z.1) (K ×ˢ Icc (0:ℝ) 1) :=
    (hu.continuous k).comp continuous_fst.continuousOn (fun _ h => h.1)
  exact (h i).add (((h j).sub (h i)).mul continuous_snd.continuousOn)

lemma relation_compact (hc : IsCompact K) (hu : Walls K u) (hv : Walls K v) :
    IsCompact (relation K u v) := by
  let T := K ×ˢ Icc (0:ℝ) 1
  have eq : relation K u v = ⋃ i, ⋃ j, ⋃ (_ : Adj i j), panel u v i j '' T := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨h,i,j,adj,t,ht,eq,ey⟩
      exact ⟨i,j,adj,(z.1.1,t),⟨h,ht⟩,Prod.ext (Prod.ext rfl eq) ey⟩
    rintro ⟨i,j,adj,⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    exact ⟨hx,i,j,adj,t,ht,rfl,rfl⟩
  rw [eq]
  exact isCompact_iUnion fun i => isCompact_iUnion fun j => isCompact_iUnion fun _ =>
    (hc.prod isCompact_Icc).image_of_continuousOn
      ((continuous_fst.continuousOn.prodMk (track_cont hu i j)).prodMk (track_cont hv i j))

omit [NormedSpace ℝ E] in
lemma continuous_of_graph {s : E × ℝ → ℝ} (hc : IsCompact (relation K u v))
    (he : ∀ z : (E × ℝ) × ℝ,
      z ∈ relation K u v ↔ z.1 ∈ region K u ∧ s z.1 = z.2) :
    ContinuousOn s (region K u) := by
  rw [continuousOn_iff_isClosed]
  intro A hA
  let W := relation K u v ∩ Prod.snd ⁻¹' A
  have hW : IsCompact W := hc.inter_right (hA.preimage continuous_snd)
  refine ⟨Prod.fst '' W,(hW.image continuous_fst).isClosed,?_⟩
  ext z
  constructor
  · rintro ⟨hz,hk⟩
    exact ⟨⟨(z,s z),⟨(he _).mpr ⟨hk,rfl⟩,hz⟩,rfl⟩,hk⟩
  rintro ⟨⟨p,⟨hp,ha⟩,rfl⟩,h⟩
  exact ⟨show s p.1 ∈ A from ((he p).mp hp).2.symm ▸ (show p.2 ∈ A from ha),h⟩

end Vertical

end
end StructureCompetition.ProjectionBands
