module

public import LogRank.SpanListMenu

/-! The selected rank and stability exponent alone pay for the
many disjoint representations in each answer class. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SpanList

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}


def copies (r k : ℕ) := r^(30*k)

theorem capacity (hr : 2 ≤ r) (hk : k ≤ r) (hs : s ≤ r) :
    Bracket.reserve (64*r) s k * (copies r k * k) < r^(5+41*k) := by
  have hh : 2*s ≤ r^2 := by simpa only [sq] using Nat.mul_le_mul hr hs
  have hq := Nat.pow_le_pow_left (Bracket.rate_paid hr) k
  have hm := Nat.mul_le_mul (Nat.mul_le_mul hh hq) (Nat.mul_le_mul_left (copies r k) hk)
  apply hm.trans_lt
  unfold copies
  rw [← pow_mul,← pow_add,← pow_succ,← pow_add]
  exact Nat.pow_lt_pow_right hr (by omega)

variable [Fintype X] [Fintype Y]

theorem supply (hc : Stable f d (5+41*k)) :
    (bitMatrix f).rank^(5+41*k) ≤ Fintype.card Y := by
  have hh := Echo.distinct hc.swap
  rw [swap_rank] at hh
  exact hh.trans (Fintype.card_range_le _)

end LogRank.SpanList
