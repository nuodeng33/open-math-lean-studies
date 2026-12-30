module

public import LogRank.SpanListStep

/-! Produce a full basis along every path, preserving an injection
at the first different branch when read in reverse order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SpanList

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}


variable [Fintype X] [Fintype Y]

def seen (z : Fin n → X) := univ.image z

omit [Fintype X] in
theorem seen_len (z : Fin n → X) : (seen z).card ≤ n :=
  card_image_le.trans (by simp)

omit [Fintype X] in
theorem cons_seen (z : Fin n → X) (i : X) :
    seen (Fin.cons i z) = insert i (seen z) := by
  ext j
  simp [seen,Fin.exists_fin_succ,eq_comm]

theorem family (hs : Stable f d a) (ha : 0 < a) (hr : 2 ≤ (bitMatrix f).rank)
    (hn : n ≤ (bitMatrix f).rank) :
    ∃ L : Input n (breadth f) → Fin n → X, Separates L ∧
      ∀ p, n ≤ rrank (bitMatrix f) (seen (L p)) := by
  induction n with
  | zero =>
    refine ⟨fun _ => Fin.elim0,?_,fun _ => Nat.zero_le _⟩
    intro p q h
    exact (h (Subsingleton.elim p q)).elim
  | succ n ih =>
    obtain ⟨L,hL,h⟩ := ih (by omega)
    have hw (p) : (seen (L p)).card < (bitMatrix f).rank :=
      (seen_len _).trans_lt hn
    choose u hu using fun p => outside hs ha hr _ (hw p)
    let P (p : Input (n+1) (breadth f)) : Fin (n+1) → X :=
      Fin.cons (u (Fin.tail p) (p 0)) (L (Fin.tail p))
    refine ⟨P,?_,fun p => ?_⟩
    · intro p q hp
      by_cases ht : Fin.tail p = Fin.tail q
      · have hq : p 0 ≠ q 0 := fun hi => hp (by
          rw [← Fin.cons_self_tail p,← Fin.cons_self_tail q,hi,ht])
        refine ⟨0,hq,?_⟩
        simp only [P,Fin.cons_zero,ht]
        exact (u (Fin.tail q)).injective.ne hq
      obtain ⟨j,hj,hj'⟩ := hL _ _ ht
      exact ⟨j.succ,hj,by simpa only [P,Fin.cons_succ] using hj'⟩
    unfold P
    rw [cons_seen]
    exact Nat.succ_le_of_lt ((h _).trans_lt (rrank_insert _ _ _ (hu _ _)))

end LogRank.SpanList
