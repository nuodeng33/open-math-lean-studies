module

public import LogRank.FrontierLog

/-! The sum of the two logarithmic rank decreases is nearly two even with very unequal branches. -/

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

theorem linear_gain (hk : 0 < k) (hj : j ≤ k) :
    (k:ℝ) - (max 1 j : ℕ) ≤ k * (ell k - ell j) := by
  have hh := tangent hk (show 0 < max 1 j by omega)
  have he : ell (max 1 j) = ell j := by simp [ell]
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (sub_nonneg.mpr (ell_mono hj)) log_le) (by positivity))

theorem twice (j : ℕ) : ell (2*max 1 j) = 1 + ell j := by
  rw [ell,max_eq_right (by omega : 1 ≤ 2*max 1 j),Nat.cast_mul,Nat.cast_ofNat,
    logb_mul (by norm_num) (by positivity),logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
  rfl

theorem joint_gain (hk : 0 < k) (ht : 4 ≤ t) (hj : 2*(j+u) ≤ 2*k+t) :
    2*(k:ℝ) - 4*t ≤ k*((ell k - ell j) + (ell k - ell u)) := by
  have ha := tangent hk (show 0 < 2*max 1 j by omega)
  have hb := tangent hk (show 0 < 2*max 1 u by omega)
  have he : (max 1 j : ℕ)+(max 1 u : ℕ) ≤ k+t := by omega
  have he' : ((max 1 j : ℕ):ℝ)+(max 1 u : ℕ) ≤ k+t := by exact_mod_cast he
  rw [twice,Nat.cast_mul,Nat.cast_ofNat] at ha hb
  have hh := mul_le_mul_of_nonneg_left log_ge (show (0:ℝ) ≤ t by positivity)
  apply le_of_mul_le_mul_right _ (by linarith only [log_ge] : (0:ℝ)<log 2)
  linarith only [ha,hb,he',hh]

end LogRank.Frontier
