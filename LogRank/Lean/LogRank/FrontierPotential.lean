module

public import LogRank.FrontierSizes

/-! A concave potential in log rank allows the gains at different remaining depths to telescope. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


def top (n : ℕ) := n+1+32768*width n

def pot (n k : ℕ) : ℝ := (top n:ℝ)^2 - ((top n:ℝ)-ell k)^2

theorem ell_bounds (hk : k ≤ 2^n) :
    0 ≤ ell k ∧ (slope n k:ℝ) ≤ top n - ell k ∧ ell k ≤ n := by
  have hz : ell 0 = 0 := by simp [ell,Real.logb]
  have hl := (ell_mono (lt_two_height k).le).trans_eq (ell_pow _)
  have he : slope n k + height k ≤ top n := by
    have := log_order hk
    unfold slope top lost height
    omega
  have he' : (slope n k:ℝ)+height k ≤ top n := by exact_mod_cast he
  exact ⟨hz.symm.trans_le (ell_mono (Nat.zero_le k)),by linarith,
    (ell_mono hk).trans_eq (ell_pow _)⟩

theorem supporting (hk : k ≤ 2^n) (hj : j ≤ k) :
    2*(slope n k:ℝ)*(ell k - ell j) ≤ pot n k - pot n j := by
  have hh := mul_le_mul_of_nonneg_right (ell_bounds hk).2.1
    (sub_nonneg.mpr (ell_mono hj))
  unfold pot
  linarith only [hh,sq_nonneg (ell k-ell j)]

theorem pot_mono (hj : j ≤ k) (hk : k ≤ 2^n) : pot n j ≤ pot n k := by
  have h := sub_nonneg.mpr (ell_mono hj)
  exact sub_nonneg.mp (le_trans (by positivity) (supporting hk hj))

theorem pot_pos (hk : k ≤ 2^n) : 0 ≤ pot n k := by
  have hz : pot n 0 = 0 := by simp [pot,ell,Real.logb]
  exact hz.symm.trans_le (pot_mono (Nat.zero_le k) hk)

theorem Fits.fall (hh : Fits n k j c) (hr : r ≤ j) (hk : k ≤ 2^n) :
    4*((c:ℝ)+3*width n) ≤ pot n k - pot n r := by
  have hj := smaller hh
  have h := supporting hk hj.le
  have hx := pot_mono hr (hj.le.trans hk)
  unfold Fits at hh
  linarith

end LogRank.Frontier
