module

public import LogRank.ArcMarkRates
public import LogRank.RamseyCount

/-! Factorial estimates for a descending product and the remaining powers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

private theorem price_choose {h k : ℕ} (hh : h ≤ k) :
    (k:ℝ)^h ≤ (4:ℝ)^h * h.factorial * k.choose h := by
  have hf : (h:ℝ)^h ≤ (4:ℝ)^h * h.factorial := by
    exact_mod_cast FourTree.factorial_price h
  exact (choose_scaled hh).trans (mul_le_mul_of_nonneg_right hf (by positivity))

theorem price_desc {k d h : ℕ} (hd : k+k = d) (hh : h ≤ k) :
    (d:ℝ)^h ≤ (8:ℝ)^h * (k.descFactorial h:ℝ) := by
  rw [← hd,Nat.cast_add,← two_mul,mul_pow]
  apply (mul_le_mul_of_nonneg_left (price_choose hh) (by positivity : 0 ≤ (2:ℝ)^h)).trans_eq
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    show (8:ℝ)^h = 2^h * 4^h by rw [← mul_pow]; norm_num]
  ring

theorem price_add_sharp (h n : ℕ) :
    ((h:ℝ)+2*n)^(2*n) ≤ (2:ℝ)^(2*h+8*n) * (n.factorial:ℝ)^2 := by
  have he : ((h:ℝ)+2*n)^n ≤ (2:ℝ)^(h+4*n) * n.factorial := by
    have ht := price_choose (show n ≤ h+2*n by omega)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ht
    have hc : ((h+2*n).choose n:ℝ) ≤ (2:ℝ)^(h+2*n) := by
      exact_mod_cast Nat.choose_le_two_pow (h+2*n) n
    apply (ht.trans (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq
    rw [show (4:ℝ)^n = 2^(2*n) by rw [pow_mul]; norm_num,
      show h+4*n = 2*n+(h+2*n) by omega,pow_add]
    ring
  rw [Nat.mul_comm 2 n,pow_mul]
  apply (pow_le_pow_left₀ (by positivity) he 2).trans_eq
  rw [mul_pow,← pow_mul,show (h+4*n)*2 = 2*h+8*n by omega]

theorem price_self_sharp (h : ℕ) :
    (h:ℝ)^(2*h) ≤ (2:ℝ)^(4*h) * (h.factorial:ℝ)^2 := by
  have hf : (h:ℝ)^h ≤ (4:ℝ)^h * h.factorial := by
    exact_mod_cast FourTree.factorial_price h
  rw [Nat.mul_comm 2 h,pow_mul]
  apply (pow_le_pow_left₀ (by positivity) hf 2).trans_eq
  rw [mul_pow,show (4:ℝ)^h = 2^(2*h) by rw [pow_mul]; norm_num,← pow_mul,
    show 2*h*2 = 4*h by omega]

private theorem price_relax {n a b : ℕ} (hab : a ≤ b) :
    (2:ℝ)^a * (n.factorial:ℝ)^2 ≤ (2:ℝ)^b * (n.factorial:ℝ)^4 := by
  have hf : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hab)
    (pow_le_pow_right₀ hf (by decide)) (by positivity) (by positivity)

theorem price_add (h n : ℕ) :
    ((h:ℝ)+2*n)^(2*n) ≤ (2:ℝ)^(16*(h+n)) * (n.factorial:ℝ)^4 :=
  (price_add_sharp h n).trans (price_relax (by omega))

theorem price_self (h : ℕ) :
    (h:ℝ)^(2*h) ≤ (2:ℝ)^(16*h) * (h.factorial:ℝ)^4 :=
  (price_self_sharp h).trans (price_relax (by omega))

end LogRank.Square.Fast.Arc
