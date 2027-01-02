module

public import LogRank.OriolePlan

/-! A common power of the physical base covers the grade and the iteration count. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open RillRun (grades slot)
variable {n s : ℕ}

private theorem grade_price (n : ℕ) :
    2*n^2*grades n ≤ 2^(17+4*n) := by
  rw [show 2*n^2*grades n = 2^17*n^4 by unfold grades slot; ring,
    pow_add,Nat.mul_comm 4 n,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

private theorem round_price (hn : 8 ≤ n) :
    (17+4*n)*rounds n ≤ 2^40*n^2 := by
  have h₁ : n ≤ n^2 := Nat.le_self_pow (by decide) _
  rw [rounds,show (17+4*n)*(32*n+1) = 128*n^2+548*n+17 by ring]
  omega

theorem purl_width (hn : 8 ≤ n) (hs : 2^(2^40*n^2) ≤ s) :
    (2*n^2*grades n)^rounds n ≤ s := by
  apply (Nat.pow_le_pow_left (grade_price n) (rounds n)).trans
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (round_price hn)).trans hs

theorem purl_price (hs : 2^(2^40*n^2) ≤ s) : 2^(256*size n) ≤ s := by
  apply le_trans _ hs
  apply Nat.pow_le_pow_right (by decide)
  unfold size
  omega

end LogRank.Oriole
