module

public import LogRank.AxisFlowSlot

/-! The truncated physical multiplier is paid once by the observed ridge at either speed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AxisFlow

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Real
open scoped Classical
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    {V : Matrix I J ℝ} {F : Matrix I I ℝ}
    {a N i o h : ℕ} {κ t n : ℝ}

theorem W_pace_le (t : ℝ) (hi : i ≤ N+1) :
    W (bandTime (N+1)) i t ≤ 2 * pace i t := by
  rw [pace,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact W_upper t (band_le_exp hi)

theorem terminal_le (N : ℕ) (t : ℝ) :
    W (bandTime (N+1)) (N+1) t ≤ 2 * exp (-2 * (bandTime (N+1)-t)) := by
  rw [← pace_exp]
  exact W_pace_le t le_rfl

theorem erase_terminal (N i : ℕ) (t : ℝ) (hi : i ≤ N+1) :
    |W (bandTime (N+1)) i t - m N i t| ≤ 2 * exp (-2 * (bandTime (N+1)-t)) := by
  by_cases he : i ≤ N
  · rw [m,ite_eq_left he,sub_self,abs_zero]
    positivity
  have hh : i = N+1 := by omega
  rw [m,ite_eq_right he,sub_zero,abs_of_pos (W_pos _ _ _),hh]
  exact terminal_le N t

theorem m_sq_bound (V : Matrix I J ℝ) (ha : a = 1 ∨ a = 2) (hk : 0 < κ)
    (N : ℕ) (t : ℝ) (k : I) :
    m N (clock V a κ N k) t ^ a ≤ 4 * x V a κ t k ^ 2 := by
  by_cases hi : clock V a κ N k ≤ N
  · rw [m,ite_eq_left hi]
    have he := pow_le_pow_left₀ (W_pos _ _ t).le
      (W_pace_le t (clock_bound V a κ N k)) a
    rw [mul_pow] at he
    have hc : (2:ℝ)^a ≤ 4 := by rcases ha with rfl|rfl <;> norm_num
    exact he.trans (mul_le_mul hc (x_lower V a hk t k hi)
      (pow_nonneg (pace_pos _ _).le _) (by norm_num))
  rw [m,ite_eq_right hi,zero_pow (by omega : a ≠ 0)]
  positivity

theorem m_le (V : Matrix I J ℝ) (ha : a = 1 ∨ a = 2) (hk : 0 < κ)
    (ht : t ≤ bandTime (N+1)) (k : I) :
    m N (clock V a κ N k) t ^ a ≤ 5 * j V a κ t k := by
  have hh := m_sq_bound V ha hk N t k
  have he := pow_le_one₀ (m_nonneg N (clock V a κ N k) t) (m_le_one _ ht) (n := a)
  rw [j,← mul_div_assoc,le_div_iff₀ (by positivity),mul_add,mul_one]
  exact (add_le_add hh (mul_le_of_le_one_left (sq_nonneg _) he)).trans_eq (by ring)

theorem m_first (V : Matrix I J ℝ) (hk : 0 < κ) (ht : t ≤ bandTime (N+1)) (k : I) :
    m N (clock V 1 κ N k) t ≤ 5 * j V 1 κ t k := by
  simpa only [pow_one] using m_le V (Or.inl rfl) hk ht k

theorem m_second (V : Matrix I J ℝ) (hk : 0 < κ) (ht : t ≤ bandTime (N+1)) (k : I) :
    m N (clock V 2 κ N k) t ^ 2 ≤ 5 * j V 2 κ t k :=
  m_le V (Or.inr rfl) hk ht k

end LogRank.AxisFlow
