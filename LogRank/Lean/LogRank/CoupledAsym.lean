module

public import LogRank.CoupledAsymPower

/-! Pass from the polynomial threshold for the auxiliary parameter to a
uniform exponential bound involving a logarithm and an iterated logarithm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

variable {D r m : ℕ}
set_option exponentiation.threshold 70000

/-- Use the successor threshold only when its logarithmic factor is
smaller than the logarithm of the shifted log rank. -/
theorem coupled_log_bound {x J : ℝ} (hx : 1 ≤ x) (hJ : 1 ≤ J)
    (h : J ≤ 1 + 393216*(x+1)^2*Real.log (x+2)) :
    J ≤ (1255*x)^2 * (1+Real.log J) := by
  have hn : 0 ≤ Real.log J := Real.log_nonneg hJ
  have hp : 1 ≤ x^2 := one_le_pow₀ hx
  have h₁ : x ≤ x^2 := le_self_pow₀ hx (by decide)
  rcases le_total J (x+2) with he|he
  · apply he.trans
    apply le_trans _ (le_mul_of_one_le_right (sq_nonneg (1255*x))
      (show 1 ≤ 1+Real.log J by linarith only [hn]))
    nlinarith only [hp,h₁]
  have hs : (x+1)^2 ≤ (2*x)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have ht := Real.log_le_log (by linarith) he
  have hb : 0 ≤ Real.log (x+2) := Real.log_nonneg (by linarith)
  apply h.trans
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 393216))
    ht hb (by positivity)
  nlinarith only [hu,hp,mul_nonneg (sq_nonneg x) hn]

theorem coupled_root_log (hm : 1 ≤ m) (hr : r+1 ≤ (m+2)^(393216*(m+1)^2)) :
    let J := 1+Real.log ((r:ℝ)+1)
    J ≤ 1255*(m:ℝ)*Real.sqrt (J * (1+Real.log J)) := by
  intro J
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hJ : 1 ≤ J := le_add_of_nonneg_right (Real.log_nonneg (by simp))
  have h₁ : 0 ≤ J := zero_le_one.trans hJ
  have h₂ : 0 ≤ 1+Real.log J := add_nonneg zero_le_one (Real.log_nonneg hJ)
  have hc : (r:ℝ)+1 ≤ ((m:ℝ)+2)^(393216*(m+1)^2) := by exact_mod_cast hr
  have ht := Real.log_le_log (by positivity) hc
  rw [Real.log_pow] at ht
  push_cast at ht
  have hu := coupled_log_bound hm' hJ (add_le_add_right ht 1)
  apply (sq_le_sq₀ h₁ (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (mul_nonneg h₁ h₂),sq J]
  exact (mul_le_mul_of_nonneg_left hu h₁).trans_eq (mul_left_comm ..)

theorem coupled_real
    (h : ∀ m v : ℕ, 1 ≤ m → (2*(m+1)+2)^65536 ≤ v → r ≤ (v^(m+1))^m →
      D ≤ (v^(m+1))^8500)
    (h0 : D ≤ r+1) :
    (D:ℝ) ≤ Real.exp (21335000 * Real.sqrt ((1+Real.log ((r:ℝ)+1)) *
      (1+Real.log (1+Real.log ((r:ℝ)+1))))) := by
  by_cases hd : D = 0
  · rw [hd,Nat.cast_zero]
    exact (Real.exp_pos _).le
  obtain ⟨m,hm,hr,hp⟩ := coupled_index h h0
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hd' : 0 < (D:ℝ) := by positivity
  have hc : (D:ℝ)^m ≤ ((r:ℝ)+1)^17000 := by exact_mod_cast hp
  have ht := Real.log_le_log (by positivity) hc
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at ht
  let J := 1+Real.log ((r:ℝ)+1)
  apply (Real.log_le_iff_le_exp hd').mp
  apply le_of_mul_le_mul_left _ hm'
  calc
    _ ≤ 17000 * Real.log ((r:ℝ)+1) := ht
    _ ≤ 17000 * J := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by norm_num)
    _ ≤ 17000 * (1255*(m:ℝ)*Real.sqrt (J * (1+Real.log J))) :=
      mul_le_mul_of_nonneg_left (coupled_root_log hm hr) (by norm_num)
    _ = (m:ℝ) * (21335000 * Real.sqrt (J * (1+Real.log J))) := by ring

end LogRank.Grade
