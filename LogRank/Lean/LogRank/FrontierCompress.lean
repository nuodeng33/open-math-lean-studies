module

public import LogRank.FrontierInduction

/-! The loss from reducing very long input alphabets is charged just once before rank induction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


theorem pack (hh : c ≤ 88*n*(n+1)+2) :
    c+2*height (base n)+10 ≤ base n := by
  have hu := base_height n
  have hv : Nat.log 2 n ≤ n := log_order (Nat.lt_two_pow_self (n := n)).le
  unfold width height at hu
  have hx : c+2*height (base n)+10 ≤ 88*n*(n+1)+2 + 4*(n+1+12)+10 := by
    unfold height
    omega
  apply hx.trans
  unfold base
  nlinarith only [Nat.zero_le n,Nat.zero_le (n^2)]

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem save_short (hs : Savings f n) (hn : 0 < n)
    (hd : 2*n < detCommComplexity f) :
    ∃ (l : Fin (2^base n) → X) (e : Fin (2^base n) → Y),
    let G := fun i j : Fin (2^base n) => f (l i) (e j)
    Savings G n ∧ (commMatrix G).rank ≤ (commMatrix f).rank ∧
      detCommComplexity f ≤ detCommComplexity G + 2*n := by
  let c := detCommComplexity f - (2*n+1)
  have hh : c ≤ 88*n*(n+1)+2 := (Nat.sub_le _ _).trans (hs.avoid.bound hn).2
  have hm := hs.small hn
  have ht := log_order (by omega : (commMatrix f).rank ≤ 2^n)
  have hc : c+2*min c (Nat.log 2 (commMatrix f).rank) < detCommComplexity f := by
    unfold c
    omega
  obtain ⟨l,e,he⟩ := (Condense.robust (pack hh) hc).choose
  refine ⟨l,e,hs.pull l e,rank_pullInputs f l e,?_⟩
  unfold c at he
  omega

theorem fit_card (n : ℕ) : Short (Fin (2^base n)) n := by
  unfold Short
  rw [Fintype.card_fin,pow_succ]
  have := Nat.two_pow_pos (base n)
  omega

end LogRank.Frontier
