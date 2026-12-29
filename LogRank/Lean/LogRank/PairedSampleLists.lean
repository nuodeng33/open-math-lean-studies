module

public import LogRank.PairedSampleCost

/-! One list of pairs with distinct projections and no cheap sublist in the tested range. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairedSample

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable [Fintype Z] [Nonempty Z] {f : X → Y → Bool} {l : Z → X} {e : Z → Y} {c : Bool}

def repeatSet (l : Z → X) (a : ℕ) :=
  univ.filter fun w : Fin (2^a) → Z => ¬ Function.Injective (l ∘ w)

theorem repeats (h : SparsePairs f l e c a) :
    4*(repeatSet l a).card < Fintype.card Z^(2^a) := by
  by_contra! hv
  have hn := card_pos.mp (Nat.pos_of_mul_pos_left
    ((pow_pos (Fintype.card_pos (α := Z)) _).trans_le hv))
  obtain ⟨⟨i,j⟩,U,_,hu,hq⟩ := Sample.fix_code _ hn
    (fun z : Fin (2^a) × Fin (2^a) => fun w =>
      z.1 ≠ z.2 ∧ l (w z.1) = l (w z.2)) (by
        intro w hw
        have hi := (mem_filter.mp hw).2
        unfold Function.Injective at hi
        push Not at hi
        obtain ⟨i,j,he,hg⟩ := hi
        exact ⟨(i,j),hg,he⟩)
  have hs : Fintype.card Z^(2^a) ≤ 2^Nested.price a*U.card := by
    apply (hv.trans (Nat.mul_le_mul_left _ hu)).trans
    rw [← mul_assoc,Fintype.card_prod,Fintype.card_fin,show 4 = (2:ℕ)^2 by decide,
      ← pow_add,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold Nested.price;omega))
  let u : Fin 1 ↪ Fin (2^a) := ⟨fun _ => i,fun x y _ => Subsingleton.elim x y⟩
  obtain ⟨z,T,hT,ht⟩ := Sample.leave u U hs
  apply (h.hits (l (z j))).not_ge
  apply Sample.product_lower (Nat.succ_pos _) _ _ hT (pow_one _).ge
  intro v j' k
  obtain ⟨w,hw,he,hf⟩ := ht _ j'
  rw [← he]
  have hne : j ∉ Set.range u := by
    rintro ⟨_,hl⟩
    exact (hq w hw).1 hl
  exact mem_filter.mpr ⟨mem_univ _,(hq w hw).2.trans (congrArg l (hf j hne))⟩

variable [Fintype X] [Fintype Y]

theorem lists (hr : (commMatrix f).rank ≤ r) (h : SparsePairs f l e c a) :
    ∃ w : Fin (2^a) → Z, Function.Injective (l ∘ w) ∧
      Function.Injective (e ∘ w) ∧ ¬ Short f l e r w := by
  let S := cheap f l e r a ∪ repeatSet l a ∪ repeatSet e a
  have hc : S.card < (univ : Words Z (2^a)).card := by
    have he : S.card ≤ (cheap f l e r a).card + (repeatSet l a).card + (repeatSet e a).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have h₁ := short_rare hr h
    have h₂ := repeats h
    have h₃ := repeats h.flip
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    omega
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨w,Classical.byContradiction ?_,Classical.byContradiction ?_,?_⟩
  · exact fun hv => hw (mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨mem_univ _,hv⟩)))
  · exact fun hv => hw (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hv⟩))
  exact fun hv => hw (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hv⟩)))

end LogRank.PairedSample
