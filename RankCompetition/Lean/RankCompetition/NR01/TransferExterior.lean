module

public import RankCompetition.NR01.TransferFree
public import RankCompetition.NR01.TransferVertexOrder

/-! Estimate the number of outside patterns by looking at a single
section with both triangular choices fixed. The section can contain
vertices that the original projection does not expose. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

open RankCompetition.NR01.Odd Odd.Slice

variable {n r : ℕ} [NeZero n] {p : Pair n r}
  {D E : Finset (Fin r)}

def ExteriorSmall (p : Pair n r) (D E : Finset (Fin r)) :=
  ∀ T U, T ⊆ (D ∪ E)ᶜ → U ⊆ (D ∪ E)ᶜ → MissingFace p T → MissingFace p U → T = U

namespace FreeTriangles

variable (h : FreeTriangles p D E)

include h

lemma defect (hn : 3 ≤ n) (x : LiftVertices p) (i : Fin r) (hi : i ∈ (D ∪ E)ᶜ)
    (hu : ¬∃ j ∈ (incompatibility (act p)).neighbors (D ∪ E)ᶜ i, j ∈ act p x) :
    ∃ T ⊆ (D ∪ E)ᶜ, MissingFace p T ∧ i ∈ T ∧ T.erase i ⊆ act p x := by
  let F := act p x \ (D ∪ E)
  have hF : F ⊆ (D ∪ E)ᶜ := fun _ hk => mem_compl.mpr (mem_sdiff.mp hk).2
  have h₀ : i ∉ act p x := fun he => hu ⟨i,(incompatibility (act p)).neighbors_mem hi,he⟩
  have h₁ : ¬Together p (insert i F) := by
    intro he
    have hq : insert i F = F := h.exterior_max x he (insert_subset hi hF) (subset_insert _ _)
    exact h₀ (mem_sdiff.mp (hq ▸ mem_insert_self i F : i ∈ F)).1
  have h₂ (j) (hj : j ∈ F) : Together p {i,j} := by
    by_contra he
    have hne : ¬∃ y, i ∈ act p y ∧ j ∈ act p y :=
      fun ⟨y,hy,hz⟩ => he ⟨y,insert_subset hy (singleton_subset_iff.mpr hz)⟩
    exact hu ⟨j,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inr hne⟩,hF hj⟩,
      (mem_sdiff.mp hj).1⟩
  have h₃ : PairwiseTogether p (insert i F) := by
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · simpa using label_present p hn _
    · exact h₂ b hb'
    · rw [pair_comm]
      exact h₂ a ha'
    exact ⟨x,insert_subset (mem_sdiff.mp ha').1 (singleton_subset_iff.mpr (mem_sdiff.mp hb').1)⟩
  obtain ⟨T,hT,hM⟩ := find_missing h₃ h₁
  refine ⟨T,hT.trans (insert_subset hi hF),hM,?_,?_⟩
  · by_contra he
    apply hM.2.1
    refine ⟨x,?_⟩
    intro k hk
    exact (mem_sdiff.mp ((mem_insert.mp (hT hk)).resolve_left (by rintro rfl;contradiction))).1
  intro k hk
  exact (mem_sdiff.mp ((mem_insert.mp (hT (mem_erase.mp hk).2)).resolve_left
    (mem_erase.mp hk).1)).1

lemma section_bound (hn : 3 ≤ n) (hs : ExteriorSmall p D E) (x : LiftVertices p) :
    4*(sectionAt p D E x).card ≤ budget (r-6+1) := by
  let R := (D ∪ E)ᶜ
  let A := act p
  let W := sectionAt p D E x
  let g := incompatibility A
  have hcard : R.card = r-6 := by
    unfold R
    rw [card_compl,h.six,Fintype.card_fin]
  have hr : Reversible A := vertices_reversible _ _
  have hf (y) (hy : y ∈ W) (z) (hz : z ∈ W) (i) (hi : i ∉ R) :
      i ∈ A y ↔ i ∈ A z := by
    have he : i ∈ D ∪ E := by simpa only [R,mem_compl,not_not] using hi
    have hh := (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
    simpa only [A,mem_inter,and_iff_left he] using
      (show i ∈ act p y ∩ (D ∪ E) ↔ i ∈ act p z ∩ (D ∪ E) by rw [hh])
  have hp (y) (_ : y ∈ W) (i) (hi : i ∈ A y) (j) (hj : j ∈ A y)
      (he : j ∈ g.near i) : i = j :=
    (mem_filter.mp he).2.resolve_right (fun hh => hh ⟨y,hi,hj⟩)
  rw [← hcard]
  by_cases hd : ∀ y ∈ W, ∀ i ∈ R, ∃ j ∈ g.neighbors R i, j ∈ A y
  · exact budget_from_graph ((show g.State A W R from ⟨hf,hp,hd⟩).bound hr)
  have hx : ∃ y ∈ W, ∃ i ∈ R, ¬∃ j ∈ g.neighbors R i, j ∈ A y := by
    by_contra! hh
    exact hd hh
  obtain ⟨y,_,i,hi,hu⟩ := hx
  obtain ⟨T,hT,hM,_,_⟩ := h.defect hn y i hi hu
  have he : g.Extra A W R T := by
    refine ⟨hM.1,hT,hf,hp,fun z _ he => hM.2.1 ⟨z,he⟩,?_⟩
    intro z _ j hj
    by_cases hh : ∃ l ∈ g.neighbors R j, l ∈ A z
    · exact Or.inl hh
    obtain ⟨U,hU,hN,he,hs'⟩ := h.defect hn z j hj hh
    rw [hs _ _ hT hU hM hN]
    exact Or.inr ⟨he,hs'⟩
  exact he.bound hr

end FreeTriangles
end RankCompetition.NR01.Transfer
