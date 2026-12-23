module

public import StructureCompetition.IsolatedGaps.QuarticPlane

/-! A free line in every ordinary output fiber, including true two-step extensions. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set
open scoped Polynomial
noncomputable section

variable {d : ℕ} {l : Level} {V W : Reg} {c : ℝ}

def HasLine {d : ℕ} (S : Set (VectorAt d)) (x : VectorAt d) :=
  ∃ t, ∀ p ∈ slopeLow t, x + coordinates (d+1) p ∈ S

lemma HasLine.mono {S T : Set (VectorAt d)} {x : VectorAt d}
    (h : HasLine S x) (ht : S ⊆ T) : HasLine T x := by
  obtain ⟨t,he⟩ := h
  exact ⟨t,fun p hp => ht (he p hp)⟩

lemma saturated_line {P : ℝ[X] → Prop} (hd : 4 < d)
    (hp : ∀ p, P p → ∀ q ∈ early, P (p+q))
    {x : VectorAt d} (hx : x ∈ saturate d P) : HasLine (saturate d P) x := by
  obtain ⟨p,h,hd',_,a,b,ha,rfl⟩ := hx
  refine ⟨(4*b+0)/a,?_⟩
  intro q hq
  obtain ⟨u,hu,rfl⟩ := lift_low ha b 0 hq
  have he := degree_add_small hd' hd hu
  have hw : u ∈ early := by simpa [slopeLow,slopeQuartic,early] using hu
  exact ⟨p+u,hp p h u hw,he,nonzero_lead he (by omega),a,b,ha,by rw [add_comp,coordinate_add]⟩

lemma Basic.early (h : Basic l c V) : PencilSelection.early ≤ V := by
  rcases h.cases_head with ⟨Y,z,g,_,rfl⟩|⟨Y,z,g,a,_,_,rfl⟩
  · exact ((early_le_V _).trans (old_V _ _)).trans le_sup_left
  exact ((early_le_V _).trans (old_V _ _)).trans le_sup_left

lemma Reach.early (h : Reach c l V) : PencilSelection.early ≤ V := by
  cases h with
  | basic h => exact h.early
  | step _ hw hs => exact hw.early.trans (program_contains hs)
  | twice hw hs _ _ hr => exact (hw.early.trans (program_contains hs)).trans (program_contains hr)

lemma Prepared.early (h : Prepared l V) : PencilSelection.early ≤ V := by
  obtain ⟨k,z,b,_,rfl⟩ := h
  exact ((early_le_V _).trans (old_V _ _)).trans le_sup_left

theorem total_line {x : VectorAt l.degree} (h : x ∈ total l c) :
    HasLine (total l c) x := by
  have hd : 4 < l.degree := by have := l.degree_pos;omega
  rcases h with h|h
  · apply HasLine.mono _ subset_union_left
    refine saturated_line (P := InImage l c) hd ?_ h
    rintro p ⟨V,hv,hp⟩ q hq
    exact ⟨V,hv,V.add_mem hp (hv.early hq)⟩
  apply HasLine.mono _ subset_union_right
  cases l
  · exact (Set.notMem_empty _ h).elim
  · exact (Set.notMem_empty _ h).elim
  refine saturated_line (P := After .six 2) hd ?_ h
  rintro p ⟨V,hv,W,hw,hp⟩ q hq
  exact ⟨V,hv,W,hw,W.add_mem hp (program_contains hw (hv.early hq))⟩

theorem genuine_line {x : VectorAt l.degree} (h : x ∈ genuine l) :
    HasLine (genuine l) x := by
  obtain ⟨m,hm,hx⟩ := h
  have hd : 4 < l.degree := by have := l.degree_pos;omega
  refine HasLine.mono (saturated_line (P := FreeRead m (l.budget-m.budget)) hd ?_ hx)
    (fun _ he => ⟨m,hm,he⟩)
  rintro p ⟨P,W,hw,hp⟩ q hq
  have h₀ : q ∈ actual m P := old_mem (old_V _ _ (early_le_V _ hq))
  exact ⟨P,W,hw,W.add_mem hp (program_contains hw h₀)⟩

end

end StructureCompetition.IsolatedGaps
