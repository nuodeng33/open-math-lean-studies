module

public import LogRank.AsymSizes

/-! Square-root logarithmic scale for every rank cap, including zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

/-- Keep the first loss on the square root scale of the rank bit length,
using an extra factor of bit length in the exponent on the other side. -/
theorem root_sizes (hn : 1 ≤ n) (hr : height r ≤ n*n) :
    Blocks (2^(1600000*n)) (2^(1140000*((height n+1)*n))) r := by
  have hv := height_pos n
  have hx : height n ≤ n := Nat.log_lt_self _ (by omega)
  have hh : 2*n+2 ≤ 2^(height n+1) := by
    rw [pow_succ']
    have := lt_two_height n
    omega
  have hw : n ≤ (height n+1)*n := Nat.le_mul_of_pos_left _ (by omega)
  have hs : r+1 ≤ 2^(n*n) := (lt_two_height r).trans_le
    (Nat.pow_le_pow_right (by decide) hr)
  intro X Y _ _ _ _ f hf
  obtain ⟨S,T,w,hS,hT,hf'⟩ := sizes hn le_rfl (Nat.succ_pos _) hw hh hs f hf
  exact ⟨S,T,w,hS.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))),hT,hf'⟩

def root (r : ℕ) := Nat.sqrt (height r) + 1

theorem root_pos (r : ℕ) : 1 ≤ root r := Nat.succ_pos _

theorem root_square (r : ℕ) : height r ≤ root r * root r := by
  rw [← sq]
  exact (Nat.lt_succ_sqrt' _).le

theorem rank_only (r : ℕ) :
    Blocks (2^(1600000*root r)) (2^(1140000*((height (root r)+1)*root r))) r :=
  root_sizes (root_pos r) (root_square r)

end LogRank.Asym
