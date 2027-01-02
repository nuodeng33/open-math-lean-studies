module

public import LogRank.NacreBase

/-! Choose a multiplier that pays for the full replication length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pilgrim

open MatchScale
variable {d n p : ℕ}

theorem length_bound (d : ℕ) : length d ≤ 2^(6*d+16) := by
  have hs : spread d ≤ 2^(6*d+7) := by
    calc
      _ ≤ (2^5)^(d+1)*4*2^d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
      _ = 2^(5*(d+1)+2+d) := by
        rw [← pow_mul,show (4:ℕ) = 2^2 by decide,← pow_add,← pow_add]
      _ = _ := by rw [show 5*(d+1)+2+d = 6*d+7 by omega]
  have h₀ : 0 < 2^(6*d+7) := by positivity
  calc
    _ ≤ 2^9 * 2^(6*d+7) := by unfold length; omega
    _ = _ := by rw [← pow_add,show 9+(6*d+7) = 6*d+16 by omega]

theorem length_le_p (hn : 8 ≤ n) (hd : d ≤ 32*n) (hp : 2^(4096*n) ≤ p) :
    length d ≤ p :=
  (length_bound d).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6*d+16 ≤ 4096*n)).trans hp)

theorem spread_lower (d : ℕ) : 16*d ≤ spread d := by
  have hd : d ≤ 2^d := Nat.lt_two_pow_self.le
  have hp : 18 ≤ 18^(d+1) := Nat.le_self_pow (by omega) _
  unfold spread
  exact Nat.mul_le_mul (by omega) hd

def factor (d : ℕ) := spread d / (16*d) + 1

theorem factor_pos (d : ℕ) : 0 < factor d := Nat.succ_pos _

theorem fit (d : ℕ) : 256*(8*d*factor d) ≤ length d := by
  have hh : 16*d*factor d ≤ 2*spread d := by
    rw [factor,Nat.mul_add,Nat.mul_one]
    have h₁ := Nat.mul_div_le (spread d) (16*d)
    have h₂ := spread_lower d
    omega
  unfold length
  rw [show 16*d*factor d = 2*(8*d*factor d) by ring] at hh
  omega

theorem repay (hd : 16 ≤ d) : length d ≤ 4096*d*factor d := by
  have hs : spread d < 16*d*factor d :=
    Nat.lt_mul_div_succ _ (by omega : 0 < 16*d)
  unfold length
  exact (Nat.mul_le_mul_left 256 hs).trans_eq (by ring)

end LogRank.Pilgrim
