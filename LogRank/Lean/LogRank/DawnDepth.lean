module

public import LogRank.DawnPower

/-! Bound the chosen power of two at the level of its exponent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Real

namespace Dawn

variable {d n : ℕ} {J : ℝ}

theorem depth_price (hd : d = 2^40*n^2) (hJ : 0 < J)
    (hS : (2:ℝ)^48*(n:ℝ)^2 ≤ log J) : ((2^d:ℕ):ℝ)^10 ≤ J := by
  have he : (d:ℝ) = 2^40*(n:ℝ)^2 := by exact_mod_cast hd
  rw [Nat.cast_pow,Nat.cast_ofNat,← log_le_log_iff (by positivity) hJ,
    log_pow,log_pow,Nat.cast_ofNat]
  have h₂ : log 2 ≤ 1 := by linarith only [log_two_lt_d9]
  have hu := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) d)
  rw [he] at hu ⊢
  exact le_trans (by linarith only [hu,sq_nonneg (n:ℝ)]) hS

theorem depth (hn : 1 ≤ n) (hJ : 0 < J)
    (hS : (2:ℝ)^48*(n:ℝ)^2 ≤ log J) :
    ∃ p : ℕ, 40 ≤ p ∧ 2^(4096*n) ≤ p ∧ 2^(2^40*n^2) ≤ p ∧
      capacity n ≤ p ∧ (p:ℝ)^10 ≤ J := by
  let d := 2^40*n^2
  have h₀ : 4096*n^2 ≤ d := Nat.mul_le_mul_right _ (by decide : 4096 ≤ 2^40)
  have h₁ : 4096*n ≤ d :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) n)).trans h₀
  have h₂ : 40 ≤ d := (show 40 ≤ 4096*n by omega).trans h₁
  have hc : capacity n ≤ d := by
    unfold capacity
    exact (Nat.mul_le_mul (by decide : 256 ≤ 4096)
      (Nat.pow_le_pow_left (Nat.sub_le n 2) 2)).trans h₀
  have hp : d ≤ 2^d := Nat.lt_two_pow_self.le
  exact ⟨2^d,h₂.trans hp,Nat.pow_le_pow_right (by decide) h₁,le_rfl,hc.trans hp,
    depth_price rfl hJ hS⟩

end Dawn

end LogRank.Oriole
