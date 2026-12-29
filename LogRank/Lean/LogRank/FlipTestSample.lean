module

public import LogRank.FlipTestColor

/-! Count all tag budgets, input lengths, sublists and flip tables before choosing the list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FlipTest

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally PairedSample
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Z]
    {f : X → Y → Bool} {l : Z → X} {e : Z → Y} {c : Bool}

def fail (f : X → Y → Bool) (l : Z → X) (e : Z → Y) (a r : ℕ)
    (x : Nested.Index a) (w : Fin x.2.2.val → Z) :=
  Range a r x.1.val x.2.1.val x.2.2.val ∧ easy f l e x.1.val x.2.1.val w

theorem rare (hr : (commMatrix f).rank ≤ r)
    (h : SparsePairs f l e c (scale a)) :
    4*(faults Z a (fail f l e a r)).card < Fintype.card Z^(2^a) := by
  apply all_lists
  intro x W hw hv
  obtain ⟨z,hz⟩ := (Nested.start_trace hw).alive
  exact stop hr h (hv z hz).1 hw fun y hy => (hv y hy).2

omit [Fintype X] [Fintype Y] [Nonempty Z] in
theorem weaker (h : SparsePairs f l e c (scale a)) : SparsePairs f l e c a := by
  refine ⟨h.diag,fun S hs => ?_⟩
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (show Nested.price a ≤ Nested.price (scale a) by unfold Nested.price scale;omega))).trans_lt
      (h.thin S hs)

theorem pick (hr : (commMatrix f).rank ≤ r)
    (h : SparsePairs f l e c (scale a)) :
    ∃ w : Fin (2^a) → Z, Function.Injective (l ∘ w) ∧ Function.Injective (e ∘ w) ∧
      ∀ {n d m : ℕ}, Range a r n d m → ∀ i : Fin m ↪ Fin (2^a),
        ¬ easy f l e n d (w ∘ i) := by
  let S := faults Z a (fail f l e a r) ∪ repeatSet l a ∪ repeatSet e a
  have hc : S.card < (univ : Words Z (2^a)).card := by
    have he : S.card ≤ (faults Z a (fail f l e a r)).card +
        (repeatSet l a).card + (repeatSet e a).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have h₁ := rare hr h
    have h₂ := repeats (weaker h)
    have h₃ := repeats (weaker h).flip
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    omega
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨w,Classical.byContradiction ?_,Classical.byContradiction ?_,?_⟩
  · exact fun hv => hw (mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨mem_univ _,hv⟩)))
  · exact fun hv => hw (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hv⟩))
  intro n d m q i he
  have hm := q.sample.trans (Nat.pow_le_pow_right (by decide : 0 < 2) q.hi)
  have hd := q.tags.trans (q.hi.trans (Nat.lt_two_pow_self (n := a)).le)
  apply hw
  apply mem_union_left
  apply mem_union_left
  apply into_faults
  exact ⟨⟨⟨n,Nat.lt_succ_of_le q.hi⟩,⟨d,by omega⟩,⟨m,Nat.lt_succ_of_le hm⟩⟩,i,q,he⟩

end LogRank.FlipTest
