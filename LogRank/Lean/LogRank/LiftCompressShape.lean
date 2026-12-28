module

public import LogRank.LiftCompressBlocks

/-! Every collision in the injective-sum recursion preserves the total old length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest.Blocks

open Finset
open scoped Classical

variable {I : Type} {L K : List (List I)} {u : List I}

def total (L : List (List I)) := (L.map List.length).sum

def proper (L : List (List I)) := ∀ w ∈ L, w.length ≠ 0

theorem total_cons (u : List I) (L : List (List I)) :
    total (u :: L) = u.length + total L := rfl

theorem proper_cons (u : List I) (L : List (List I)) :
    proper (u :: L) ↔ u.length ≠ 0 ∧ proper L := by
  simp [proper]

theorem total_last (L : List (List I)) (u : List I) :
    total (L ++ [u]) = total L + u.length := by
  simp [total]

theorem proper_last (L : List (List I)) (u : List I) :
    proper (L ++ [u]) ↔ proper L ∧ u.length ≠ 0 := by
  unfold proper
  rw [List.forall_mem_append]
  simp

theorem merge_shape (hl : proper L) (hk : K ∈ mergeEach u L) :
    proper K ∧ K.length = L.length ∧ total K = total L + u.length := by
  induction L generalizing K with
  | nil => simp [mergeEach] at hk
  | cons w L ih =>
    obtain ⟨hw,hp⟩ := (proper_cons w L).mp hl
    rw [mergeEach,List.mem_cons] at hk
    rcases hk with rfl|hk
    · rw [proper_cons,total_cons,total_cons,List.length_append]
      exact ⟨⟨by omega,hp⟩,rfl,by omega⟩
    obtain ⟨K,hk',rfl⟩ := List.mem_map.mp hk
    obtain ⟨hs,he,ht⟩ := ih hp hk'
    rw [proper_cons,List.length_cons,List.length_cons,he,total_cons,total_cons,ht]
    exact ⟨⟨hw,hs⟩,rfl,by omega⟩

end LogRank.NilTest.Blocks
