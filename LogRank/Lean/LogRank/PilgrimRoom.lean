module

public import LogRank.PilgrimBase

/-! The zero-rank rooms cover the physical and exceptional thresholds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pilgrim

open MatchScale
variable {d n p t : ℕ}

theorem reserve (hn : 8 ≤ n)
    (ht : 2^(2^40*n^2*p) ≤ t) : 2^40*n^2*p ≤ t ∧ p ≤ t := by
  have h₁ : 2^40*n^2*p ≤ t := Nat.lt_two_pow_self.le.trans ht
  have h₂ : 0 < n := by omega
  exact ⟨h₁,(Nat.le_mul_of_pos_left _ (by positivity)).trans h₁⟩

theorem overhead (hn : 8 ≤ n) (hd : d ≤ 32*n) (hp : 2^(4096*n) ≤ p) :
    length d * (4*d+4) ≤ 256*n^2*p := by
  have h₁ : n ≤ n^2 := Nat.le_self_pow (by decide) _
  rw [Nat.mul_comm (length d)]
  exact Nat.mul_le_mul (by omega) (length_le_p hn hd hp)

theorem room (hn : 8 ≤ n) (hd : 16 ≤ d) (hdn : d ≤ 32*n)
    (hp : 2^(4096*n) ≤ p) (ht : 2^(2^40*n^2*p) ≤ t) :
    Room d 0 t := by
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hb : (2*d+28)*d+16 ≤ 4096*n^2 := by
    have hn' : n ≤ n^2 := Nat.le_self_pow (by decide) _
    have h₂ : (2*d+28)*d ≤ (96*n)*(32*n) :=
      Nat.mul_le_mul (by omega) hdn
    rw [show 96*n*(32*n) = 3072*n^2 by ring] at h₂
    omega
  refine ⟨hd,?_,?_⟩
  · exact hb.trans ((Nat.mul_le_mul (by decide : 4096 ≤ 2^40)
      (le_refl (n^2))).trans ((Nat.le_mul_of_pos_right _ hp').trans (reserve hn ht).1))
  apply le_trans _ ht
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply le_trans _ ((overhead hn hdn hp).trans
    (Nat.mul_le_mul_right p (Nat.mul_le_mul_right _ (by decide : 256 ≤ 2^40))))
  exact Nat.mul_le_mul_left _ (by omega)

end LogRank.Pilgrim
