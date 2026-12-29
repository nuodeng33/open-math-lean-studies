module

public import LogRank.SubtableHard

/-! Sampling with replacement gives an actual restriction by taking the two images. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


variable {f : X → Y → Bool}

def cut (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (x : A) (y : B) : Bool :=
  f x.val y.val

theorem Hard.small (h : Hard f m c) :
    ∃ A : Finset X, ∃ B : Finset Y, A.card ≤ m ∧ B.card ≤ m ∧
      c < detCommComplexity (cut f A B) := by
  obtain ⟨l,e,he⟩ := h.one
  let A := univ.image l
  let B := univ.image e
  let a : Fin m → ↥A := fun i => ⟨l i,mem_image_of_mem _ (mem_univ _)⟩
  let b : Fin m → ↥B := fun j => ⟨e j,mem_image_of_mem _ (mem_univ _)⟩
  refine ⟨A,B,?_,?_,he.trans_le ((computes_min (cut f A B)).pullInputs a b).cost_le⟩
  · exact card_image_le.trans (by simp)
  · exact card_image_le.trans (by simp)

theorem monotone {A R : Finset X} {B C : Finset Y} (ha : A ⊆ R) (hb : B ⊆ C) (f : X → Y → Bool) :
    detCommComplexity (cut f A B) ≤ detCommComplexity (cut f R C) ∧
    (commMatrix (cut f A B)).rank ≤ (commMatrix (cut f R C)).rank := by
  let a : ↥A → ↥R := fun x => ⟨x.val,ha x.property⟩
  let b : ↥B → ↥C := fun y => ⟨y.val,hb y.property⟩
  exact ⟨((computes_min (cut f R C)).pullInputs a b).cost_le,rank_pullInputs (cut f R C) a b⟩

end LogRank.Subtable
