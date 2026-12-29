module

public import LogRank.PairEstimateDense

/-! The smallest permitted event is much smaller than either spectral scale or the minority density. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ProductRate

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real JointPick PairLaw PairEstimate
variable {a b c e p θ δ t μ : ℝ}

set_option exponentiation.threshold 2000

def step (k : ℕ) := (k:ℝ)⁻¹
def err (k : ℕ) := (step k)^200
def portion (k : ℕ) := 1/(2*(k+1:ℝ))

theorem step_pos (hk : 64 ≤ k) : 0 < step k :=
  inv_pos.mpr (by exact_mod_cast show 0 < k by omega)

theorem step_small (hk : 64 ≤ k) : step k ≤ 1/64 := by
  rw [step,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)

theorem step_one (hk : 64 ≤ k) : step k ≤ 1 := (step_small hk).trans (by norm_num)

theorem err_sq (k : ℕ) : precision k = (err k)^2 := by
  unfold err step precision
  rw [← pow_mul]

theorem lower_step (k : ℕ) (hk : 64 ≤ k) : threshold k ≤ step k := by
  apply inv_anti₀ (by exact_mod_cast show 0 < k by omega)
  exact_mod_cast ((Nat.lt_two_pow_self (n := k)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega : k ≤ k+2)))

theorem budget (hk : 64 ≤ k) : tiny (level k) ≤ (threshold k)^400 := by
  rw [threshold,inv_pow,← pow_mul]
  exact tiny_rev (show (k+2)*400 ≤ level k by unfold level; omega)

theorem tiny_err (hk : 64 ≤ k) : tiny (level k) ≤ (err k)^2 :=
  (budget hk).trans (by
    rw [err,← pow_mul]
    exact pow_le_pow_left₀ (tiny_pos (k+2)).le (lower_step k hk) _)

theorem tiny_half (hk : 64 ≤ k) : tiny (level k) ≤ threshold k/2 := by
  have h : tiny (level k) ≤ tiny (k+2+1) := tiny_rev (by unfold level;omega)
  simpa only [tiny,threshold,pow_succ,_root_.mul_inv_rev,div_eq_mul_inv,mul_comm] using h

theorem room (hk : 64 ≤ k) (ha : tiny k ≤ a) (hb : tiny k ≤ b) (hp : threshold k ≤ p) :
    tiny (level k) ≤ a*b*p^3*err k := by
  have h : threshold k ≤ tiny k := tiny_rev (by omega)
  have h₀ : 0 < threshold k := tiny_pos _
  apply le_trans (budget hk)
  have h₁ : threshold k ≤ 1 := tiny_le _
  apply le_trans (pow_le_pow_of_le_one h₀.le h₁ (show 205 ≤ 400 by decide))
  rw [show 205=1+1+3+200 by decide,pow_add,pow_add,pow_add,pow_one,err]
  exact mul_le_mul (mul_le_mul (mul_le_mul (h.trans ha) (h.trans hb) h₀.le
    (h₀.le.trans (h.trans ha))) (pow_le_pow_left₀ h₀.le hp _) (by positivity)
    (mul_nonneg (h₀.le.trans (h.trans ha)) (h₀.le.trans (h.trans hb))))
    (pow_le_pow_left₀ h₀.le (lower_step k hk) _) (by positivity)
    (mul_nonneg (mul_nonneg (h₀.le.trans (h.trans ha)) (h₀.le.trans (h.trans hb)))
      (pow_nonneg (h₀.le.trans hp) _))

end LogRank.ProductRate
