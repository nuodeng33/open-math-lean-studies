module

public import LogRank.JointAddressLoss

/-! Comparison from below with the least log loss of a monochromatic rectangle of the original table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

open JointSelect

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

/-- The first loss at which one of the two tests admits error at most 1/2.
These two tests need not use the same rectangle. -/
def start (f : X → Y → Bool) (n : ℕ) :=
  sInf {b : ℕ | falls f n b ∨ ¬ Resists (amplify f n) (2^(4*n)) b}

/-- The first loss at which both tests are exact on one rectangle. -/
def finish (f : X → Y → Bool) (n : ℕ) := sInf {b : ℕ | clears f n b}

theorem compare (hc : clears f n b) : start f n ≤ b := by
  obtain ⟨R,S,hR,hS,hw,_⟩ := hc
  exact Nat.sInf_le (s := {b : ℕ | falls f n b ∨ ¬ Resists (amplify f n) (2^(4*n)) b})
    (Or.inl ⟨R,S,hR,hS,hw.trans_le (by norm_num)⟩)

theorem obstruction [Nonempty X] [Nonempty Y]
    (hn : 8 ≤ n) (hl : height (commMatrix f).rank ≤ n)
    (hb : falls f n b ∨ ¬ Resists (amplify f n) (2^(4*n)) b) :
    mono f ≤ 2*(b/n)+134 := by
  have hr : mono f ≤ (commMatrix f).rank + 2 :=
    (mono_le (short f)).trans (Nat.succ_le_succ (computes_rank_succ f).cost_le)
  by_contra! hh
  have h₀ : Mixed f (2*(b/n+64)+6) := by
    by_contra h
    have := mono_le h
    omega
  have hs : (commMatrix f).rank < 2^n :=
    (lt_two_height _).trans_le (Nat.pow_le_pow_right (by decide) hl)
  have hm : 64 ≤ b/n+64 := Nat.le_add_left _ _
  have ht : b/n+64 ≤ 2^n := by omega
  have hv : b < n*(b/n+64) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mp (by omega)
  exact hb.elim (gap_of_avoids (of_mixed h₀ hm) hn hv (fit hn hv ht le_rfl)).no_fall
    (fun h => h (amplify_resists h₀ hm hn ht hv le_rfl))

end LogRank.JointAddress
