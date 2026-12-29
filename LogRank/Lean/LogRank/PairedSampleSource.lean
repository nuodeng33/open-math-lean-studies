module

public import LogRank.PairedSampleLists

/-! Extract the paired distribution from failure of an ordinary one-color cover on the original table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairedSample

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

open Literals

variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {c : Bool}

def ExistsPairs (f : X → Y → Bool) (c : Bool) (a : ℕ) :=
  ∃ (Z : Type) (_ : Fintype Z) (_ : Nonempty Z) (l : Z → X) (e : Z → Y),
    SparsePairs f l e c a

theorem pairs_of_large
    (hc : ¬ Covers f c (2^Nested.price a * (2*(commMatrix f).rank+1))) :
    ExistsPairs f c a := by
  let K := 2^Nested.price a
  have hx : ¬ Extracts (Tally.Compatible (reduced f) c) K := by
    intro he
    apply hc
    apply (reduced_covers f _ _).mp
    apply Tally.of_library
    apply he.library (Nat.two_pow_pos _)
    rw [card_univ]
    have ht := Fintype.card_le_of_injective
      (Subtype.val : Cell (reduced f) c → Set.range f × Set.range (Function.swap f))
      Subtype.val_injective
    rw [Fintype.card_prod] at ht
    have hs := ht.trans (Nat.mul_le_mul (row_card f) (column_card f))
    rw [← pow_add,← two_mul] at hs
    rw [matrix_eq]
    exact hs.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  unfold Extracts at hx
  push Not at hx
  obtain ⟨S,hs⟩ := hx
  have hn : S.Nonempty := by
    by_contra h
    have hh := hs ∅ (empty_subset _) (by simp [not_nonempty_iff_eq_empty.mp h])
    exact hh (fun _ hi => False.elim (notMem_empty _ hi))
  let l : ↥S → X := fun z => representative f z.val.val.1
  let e : ↥S → Y := fun z => representative (Function.swap f) z.val.val.2
  refine ⟨↥S,inferInstance,hn.to_subtype,l,e,⟨fun z => z.val.property,?_⟩⟩
  intro T ht
  rw [Fintype.card_coe]
  by_contra! h
  apply hs (T.image Subtype.val) ?_ ?_
  · intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact ht _ hz _ hw
  · intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact z.property
  · rw [card_image_of_injective _ Subtype.val_injective]
    exact h

end LogRank.PairedSample
