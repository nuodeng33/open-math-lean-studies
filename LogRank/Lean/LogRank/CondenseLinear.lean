module

public import LogRank.CondenseOriginal

/-! Every positive n strictly below one third of the original cost admits a square losing at most twice the bit length of n plus ten bits from maximum depth. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem fixed_size (hn : c+2*height n+10 ≤ n)
    (hd : c+2*min c (Nat.log 2 (commMatrix f).rank) < detCommComplexity f)
    (hx : 2^n ≤ Fintype.card X) (hy : 2^n ≤ Fintype.card Y) :
    Square f (2^n) c :=
  (robust hn hd).square hx hy

theorem linear (hn : 0 < n) (hd : 3*n < detCommComplexity f) :
    ∃ (a : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
      n+1 ≤ detCommComplexity (fun i j => f (a i) (e j)) + 2*height n + 10 := by
  obtain ⟨hx,hy⟩ := dimensions (show n+1 < detCommComplexity f by omega)
  by_cases hh : 2*height n + 10 ≤ n
  · let c := n-(2*height n+10)
    obtain ⟨a,e,he⟩ := fixed_size (f := f) (c := c) (n := n)
      (by omega) (by omega) hx hy
    exact ⟨a,e,by omega⟩
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^n)) ≤ Fintype.card X by simpa)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^n)) ≤ Fintype.card Y by simpa)
  exact ⟨a,e,by omega⟩

theorem third (hd : 4 ≤ detCommComplexity f) :
    ∃ n : ℕ, 0 < n ∧ 3*n < detCommComplexity f ∧ detCommComplexity f ≤ 3*n+3 ∧
      ∃ (a : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
        n+1 ≤ detCommComplexity (fun i j => f (a i) (e j)) + 2*height n + 10 := by
  let n := (detCommComplexity f-1)/3
  exact ⟨n,by omega,by omega,by omega,linear (by omega) (by omega)⟩

end LogRank.Condense
