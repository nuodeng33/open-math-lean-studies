module

public import LogRank.SparseCost

/-! A power proportional to the current vector scale suffices
to pay a fixed fraction of the total error budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SparsePhase

open LogRank.Positive Finset
variable {B d : ℕ}

def trials (B : ℕ) := (128*B)*6

theorem shrinks (hb : 0 < B) :
    0 ≤ (1-fee B)^trials B ∧ 64*(1-fee B)^trials B ≤ 1 := by
  let n := 128*B
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by unfold n; omega)
  have he : fee B = (n:ℝ)⁻¹ := by unfold fee n; push_cast; rw [one_div]
  have h₁ : 0 ≤ fee B := by rw [he]; positivity
  have h₂ : 0 ≤ 1-fee B := sub_nonneg.mpr (by rw [he]; exact inv_le_one_of_one_le₀ hp)
  have ha : (2:ℝ) ≤ (1+fee B)^n := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ fee B) n)
    rw [he,mul_inv_cancel₀ (show (n:ℝ) ≠ 0 by linarith)]
    norm_num
  have ht : (2:ℝ)*(1-fee B)^n ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right ha (pow_nonneg h₂ n)).trans
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) h₂) (by nlinarith)
  have hh := pow_le_pow_left₀ (by positivity) ht 6
  rw [mul_pow,one_pow] at hh
  refine ⟨pow_nonneg h₂ _,?_⟩
  rw [trials,pow_mul,show (64:ℝ)=2^6 by norm_num]
  exact hh

theorem penalty (b f : Bool) (hb : 0 < B) (d : ℕ) :
    let e := if f=b then (0:ℝ) else 1
    1 - (1+(d:ℝ)/8)*e ≤ (1-fee B*e)^trials B * (1-8*d*e) := by
  dsimp only
  split
  · simp
  simp only [mul_one]
  obtain ⟨hn,he⟩ := shrinks hb
  linarith only [hn,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) d)]

end LogRank.SparsePhase
