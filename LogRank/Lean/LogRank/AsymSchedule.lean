module

public import LogRank.AsymStage
public import LogRank.AsymSquare

/-! An explicit uniform choice of widths as a function of rank and the number of changes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

open Turns

theorem bin_power (hk : 1 ≤ k) (r : ℕ) : r ≤ (2^(height r/k+1))^k := by
  rw [← pow_mul]
  apply (lt_two_height r).le.trans
  apply Nat.pow_le_pow_right (by decide)
  rw [add_mul,one_mul,Nat.mul_comm (height r/k) k]
  have := Nat.mod_add_div (height r) k
  have := Nat.mod_lt (height r) hk
  omega

theorem height_budget (hr : height r ≤ n*n) :
    height r ≤ 2^(1600000*n) := by
  apply hr.trans
  have ht : n ≤ 2^n := Nat.lt_two_pow_self.le
  exact (Nat.mul_le_mul ht ht).trans (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega))

theorem schedule_price (hk : 2 ≤ k) (hn : 1 ≤ n) (hr : height r ≤ n*n)
    (hw : 1140000*((height n+1)*n) ≤ height r/k+1) :
    Turns.price k r ≤ 2^110*k*2^(height r/k+1)*(2^(1600000*n)+1) := by
  have hB : 2^(1140000*((height n+1)*n)) ≤ 2*2^(height r/k+1)*(2^(1600000*n)+1) :=
    (Nat.pow_le_pow_right (by decide) hw).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  exact Blocks.price (root_sizes hn hr) hk (by positivity) hB
    (bin_power (by omega) _) (height_budget hr)

end LogRank.Asym
