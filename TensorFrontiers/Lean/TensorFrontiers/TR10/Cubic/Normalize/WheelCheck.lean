module

public import TensorFrontiers.TR10.Cubic.Normalize.Tour
public import TensorFrontiers.TR10.Cubic.Normalize.JoinCheck

/-! Reconstructing an edge wheel, including the unique shared triangle on every step. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TensorFrontiers.TR10.Cubic.Normalize.Sparse

variable {κ δ γ α : Type} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    {p : κ → α → ℂ} {V : Submodule ℂ (α → ℂ)} {F : κ → Fin 4 → α}
    {G : Graph κ δ γ} {D : Atlas κ δ γ α} {inc : α → List κ}
    {r : γ} {u : κ} {i j : α}

omit [Fintype κ] [Fintype α] in
theorem wheel_parts (hw : wheelOk G D F inc r = true) :
    (0 < (G.wheel r).length ∧ (D.primal r).1 ≠ (D.primal r).2) ∧
      visitsAll G D F inc r = true ∧ ∀ t, arcOk G D F r t = true := by
  simp only [wheelOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  exact ⟨hw.1.1, hw.1.2, fun t => hw.2 _ (List.mem_ofFn.mpr ⟨t,rfl⟩)⟩

omit [Fintype κ] [Fintype α] in
theorem visits_complete (hp : Recorded p F) (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (hv : visitsAll G D F inc r = true)
    (hi : p u (D.primal r).1 ≠ 0) (hj : p u (D.primal r).2 ≠ 0) :
    ∃ t, (arc G r t).1 = u := by
  have h := List.all_eq_true.mp hv u ((hinc _ _).mpr hi)
  simp only [Bool.or_eq_true,Bool.not_eq_true',misses_iff hp,visits,List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨a,ha,he⟩ := h.resolve_left hj
  obtain ⟨t,rfl⟩ := List.mem_iff_get.mp ha
  exact ⟨t,he⟩

omit [Fintype κ] in
theorem arc_panel (ht : Tetra p V) (hp : Recorded p F)
    (he : ∀ e, edgeOk G F e = true)
    (t : Fin (G.wheel r).length) : Panel p (arc G r t).1 (arc G r t).2 := by
  unfold arc dir
  split
  · exact (edge_sound ht hp he _).symm
  exact edge_sound ht hp he _

omit [Fintype κ] [DecidableEq κ] in
theorem listed_other (ht : Tetra p V) (hij : i ≠ j) {a b : α}
    (ha : a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j)
    (hu : p u i ≠ 0 ∧ p u j ≠ 0 ∧ p u a ≠ 0 ∧ p u b ≠ 0) :
    supp (p u) \ {i,j} = {a,b} := by
  obtain ⟨hab,hai,haj,hbi,hbj⟩ := ha
  have hs : ({i,j} : Finset α) ⊆ supp (p u) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact in_supp.mpr hu.1
    exact in_supp.mpr hu.2.1
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_sdiff.mpr ⟨in_supp.mpr hu.2.2.1,by simp [hai,haj]⟩
    exact mem_sdiff.mpr ⟨in_supp.mpr hu.2.2.2,by simp [hbi,hbj]⟩
  rw [card_sdiff_of_subset hs, ht.four, card_pair hij, card_pair hab]

omit [Fintype κ] in
theorem checked_tour (ht : Tetra p V) (hp : Recorded p F)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (he : ∀ e, edgeOk G F e = true) (hw : wheelOk G D F inc r = true) :
    Tour p (D.primal r).1 (D.primal r).2
      (fun t => (arc G r t).1) (fun t => D.left r t.val) (fun t => D.right r t.val) ∧
    ∀ t, (arc G r t).2 = (arc G r (finRotate _ t)).1 := by
  obtain ⟨⟨hn,hij⟩,hv,ha⟩ := wheel_parts hw
  simp only [arcOk, decide_eq_true_eq, contains_iff hp] at ha
  have hnext := fun t => (ha t).2.1
  refine ⟨⟨hn,hij,?_,fun _ hi hj => visits_complete hp hinc hv hi hj,?_,?_,?_,?_,?_⟩,hnext⟩
  · intro t
    obtain ⟨_,_,_,_,_,_,_,_,hi,hj,_⟩ := ha t
    exact ⟨hi,hj⟩
  · intro t u heq
    apply Fin.ext
    exact (ha t).1.symm.trans ((congrArg (place G r) heq).trans (ha u).1)
  · exact fun t => (ha t).2.2.2.1
  · intro t
    obtain ⟨_,_,_,hab,hai,haj,hbi,hbj,hu⟩ := ha t
    exact listed_other ht hij ⟨hab,hai,haj,hbi,hbj⟩ hu
  · intro t
    have h := arc_panel ht hp he t
    rwa [hnext] at h
  exact fun t => (ha t).2.2.1

end TensorFrontiers.TR10.Cubic.Normalize.Sparse
