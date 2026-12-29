module

public import LogRank.FrontierCross

/-! Elementary logarithmic inequalities for rank ratios at the two possible frontiers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


open Real

def ell (r : ℕ) := logb 2 (max 1 r : ℕ)

theorem ell_mono (h : j ≤ r) : ell j ≤ ell r :=
  logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (by exact_mod_cast (max_le_max_left 1 h : max 1 j ≤ max 1 r))

theorem ell_pow (u : ℕ) : ell (2^u) = u := by
  rw [ell,max_eq_right (Nat.two_pow_pos _),Nat.cast_pow,Nat.cast_ofNat,logb_pow,
    logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one]

theorem ell_ne (hr : 0 < r) : ell r * log 2 = log r := by
  rw [ell,max_eq_right hr,Real.logb,div_mul_cancel₀ _ (ne_of_gt (log_pos (by norm_num)))]

theorem ell_gain (h : 2^b * max 1 j ≤ r) :
    (b:ℝ) ≤ ell r - ell j := by
  have hu := ell_mono h
  rw [ell, max_eq_right (show 0 < 2^b * max 1 j by positivity),
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,logb_mul (by positivity) (by positivity),
    logb_pow,logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one] at hu
  exact le_sub_iff_add_le.mpr hu

theorem log_le : log 2 ≤ 1 :=
  (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)

theorem log_ge : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [log_inv] at h
  linarith

theorem tangent (hk : 0 < k) (hr : 0 < r) :
    (k:ℝ) - r ≤ k * ((ell k - ell r) * log 2) := by
  have hp : (0:ℝ) < k := by positivity
  have hq : (0:ℝ) < r := by positivity
  have h := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at h
  rw [sub_mul,ell_ne hk,ell_ne hr]
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub _ (_ / _) 1,mul_div_cancel₀ _ hp.ne'] at h'
  linarith

end LogRank.Frontier
