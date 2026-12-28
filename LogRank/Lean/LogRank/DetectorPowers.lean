module

public import LogRank.DyadicDescent

/-! A fixed choice of powers for the crossed test, including the
rare-pair and reconstruction errors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Compression

open Finset Matrix Angle Real
variable {I J X Y Z H L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype L] {A B C D P Q : Matrix I I ℝ} {M : Matrix I J ℝ}
    {a b t s d r : ℝ} {g n m : ℕ}


variable {p k : ℕ}

theorem powers_range (hn : 8 ≤ n) (hk : 2^k ≤ n) :
    5*k+3 ≤ n^3 ∧ ∀ j ≤ k, n^3 ≤ replication (n^3) j ∧ replication (n^3) j ≤ n^4 := by
  have hp : k ≤ n := Nat.lt_two_pow_self.le.trans hk
  constructor
  · have hx := Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 3)
    nlinarith
  intro j hj
  exact ⟨Nat.le_mul_of_pos_right _ (by positivity),
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) hj).trans hk)).trans_eq
      (pow_succ n 3).symm⟩

theorem exp_unit_bound : exp (1:ℝ) ≤ 4 := by
  have h := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
  have hr := mul_self_le_mul_self (Real.exp_pos _).le h
  norm_num at hr
  exact hr

theorem match_error (h : b^2 ≤ p) :
    (1/4:ℝ)^(2*p) * exp (b^2) ≤ 1/2^p := by
  have hx : exp (b^2) ≤ (4:ℝ)^p := by
    apply le_trans (exp_le_exp.mpr (by simpa only [mul_one] using h : b^2 ≤ (p:ℝ)*1))
    rw [exp_natCast_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le exp_unit_bound _
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ (1/4)^(2*p)))
  rw [pow_mul,← mul_pow,← one_pow p,← div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) p

theorem match_budget (hb : 8 ≤ b) (p : ℕ) :
    (1/b^(8*p)) * (2*b^2)^(2*p) ≤ 1/2^p := by
  have hp : 0 < b := by linarith
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hb 4
  rw [pow_mul,pow_mul,← one_pow p,← div_pow,← mul_pow,← one_pow p,← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [one_pow,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_right h4 (by positivity : (0:ℝ) ≤ b^4),sq_nonneg (b^2)]

theorem crossing_threshold (hb : 8 ≤ b) :
    2*(b^8+2)/(b^64 * (b⁻¹)^2) ≤ 1/b^48 := by
  have hp : 0 < b := by linarith
  have h1 : 1 ≤ b^8 := one_le_pow₀ (by linarith)
  have h2 : 8 ≤ b^6 := hb.trans (le_self_pow₀ (by linarith : 1 ≤ b) (by decide : 6 ≠ 0))
  field_simp
  nlinarith only [h1,mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ b^8)]

theorem rare_crossing (hb : 8 ≤ b) (hp : (p:ℝ) ≤ b^4) :
    2*exp (-b^8) ≤ 1/b^(48*p) := by
  have h0 : 0 < b := by linarith
  have h1 : 1 ≤ b^5 := one_le_pow₀ (by linarith)
  have h2 : 8^3 ≤ b^3 := pow_le_pow_left₀ (by norm_num) hb _
  have hx : 1 + (↑(48*p):ℝ) * log b ≤ b^8 := by
    push_cast
    nlinarith only [h1,mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ b^5),
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h0) (Nat.cast_nonneg (α := ℝ) p),
      mul_le_mul_of_nonneg_right hp h0.le,Nat.cast_nonneg (α := ℝ) p]
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity),one_mul]
  apply le_trans _ (exp_le_exp.mpr hx)
  rw [Real.exp_add,exp_natCast_mul,exp_log h0]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (1:ℝ)]) (by positivity)

theorem cross_factor (hb : 8 ≤ b) (hp : 0 < p) :
    (2:ℝ)^(2*p) * (2*(1/b^(48*p))) ≤ (1/b^(8*p)) * (1/b^(22*p)) := by
  have h0 : 0 < b := by linarith
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2*p+1 ≤ 18*p by omega)
  have he := h.trans (pow_le_pow_left₀ (by norm_num) (by linarith : 2 ≤ b) _)
  rw [pow_succ] at he
  rw [← mul_assoc,mul_one_div,div_mul_div_comm,one_mul,← pow_add,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right he (by positivity))
  rw [← pow_add,show 18*p+(8*p+22*p) = 48*p by omega]

end LogRank.Compression
