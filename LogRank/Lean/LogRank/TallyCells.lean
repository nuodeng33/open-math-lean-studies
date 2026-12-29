module

public import LogRank.TallyRect
public import LogRank.CellTests
public import LogRank.Extraction

/-! Take compatible batches among representative cells and restore duplicates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


open Literals

variable {f : X → Y → Bool} {a : Bool}

def Compatible (f : X → Y → Bool) (a : Bool) (U : Finset (Cell f a)) :=
  ∀ z ∈ U, ∀ w ∈ U, f z.val.1 w.val.2 = a

variable [Fintype X] [Fintype Y] {U : Finset X} {V : Finset Y}

theorem extract (h : Request f U V t m b) (a : Bool) :
    Extracts (Compatible (reduced f) a) (2^(b+(t+2))) := by
  intro S
  by_cases hn : S.Nonempty
  · let _ : Nonempty ↥S := hn.to_subtype
    obtain ⟨T,ht,G,hG⟩ := rectangle h (fun z : S => representative f z.val.val.1)
      (fun z : S => representative (Function.swap f) z.val.val.2) (a := a) (fun i => i.val.property)
    refine ⟨T.image Subtype.val,?_,?_,?_⟩
    · intro x hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact z.property
    · rw [card_image_of_injective _ Subtype.val_injective]
      simpa only [Fintype.card_coe] using ht
    intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact G.property _ (hG z hz).1 _ (hG w hw).2
  rw [not_nonempty_iff_eq_empty.mp hn]
  exact ⟨∅,Subset.rfl,by simp,fun _ hx => False.elim (notMem_empty _ hx)⟩

theorem of_library (h : Library (Compatible f a) univ k) : Covers f a k := by
  obtain ⟨F,hf,hp,hu⟩ := h
  have hs (z : Cell f a) : ∃ i : F, z ∈ i.val := by
    obtain ⟨S,hS,hz⟩ := hu z (mem_univ _)
    exact ⟨⟨S,hS⟩,hz⟩
  choose p he using hs
  let e : ↥F ↪ Fin k := F.equivFin.toEmbedding.trans (Fin.castLEEmb hf)
  apply Literals.hull (e ∘ p)
  intro z w ha
  have hh := he w
  rw [← e.injective ha] at hh
  exact hp _ (p z).property z (he z) w hh


theorem Request.covers (h : Request f U V t m b) (a : Bool) :
    Covers f a (2^(b+(t+2))*(2*(commMatrix f).rank+1)) := by
  apply (reduced_covers f _ _).mp
  apply of_library
  apply (extract h a).library (by positivity)
  rw [card_univ]
  have hc := Fintype.card_le_of_injective
    (Subtype.val : Cell (reduced f) a → Set.range f × Set.range (Function.swap f))
    Subtype.val_injective
  rw [Fintype.card_prod] at hc
  have hs := hc.trans (Nat.mul_le_mul (row_card f) (column_card f))
  rw [← pow_add,← two_mul] at hs
  rw [matrix_eq]
  exact hs.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))

end LogRank.Tally
