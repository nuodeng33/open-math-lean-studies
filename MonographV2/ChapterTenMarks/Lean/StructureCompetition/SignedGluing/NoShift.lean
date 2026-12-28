module

public import StructureCompetition.SignedGluing.FixedPrefix

/-!
# The original prefix survives every sufficiently accurate unsigned test

FIVE-JOINT.md §2. If the perturbation bound is smaller than the
absolute residue, the common signed choice is forced to equal the
original residue. This gives a stronger local estimate.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {η K e : ℝ} {P : Prefix} {σ : Bool}

theorem no_shift (hk : 1 ≤ K) (he : 0 ≤ e) (h : K*e < |residue P|)
    (hs : |shift P σ e| ≤ K*e) : chosen P σ e = P := by
  have ht := (le_mul_of_one_le_left he hk).trans h.le
  have ha : |choice σ (residue P) e| = |residue P| := by
    rw [choice,orient_abs,max_eq_left ht,abs_abs]
  have hh := congrArg (fun z : ℝ => z^2) ha
  simp only [sq_abs] at hh
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hp|hp
  · rw [chosen,shift,hp,sub_self,vary_zero]
  rw [shift,hp,show -residue P-residue P=(-2)*residue P by ring,abs_mul,
    abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  exact (by linarith only [abs_nonneg (residue P),hs,h] : False).elim

theorem factor_pos (η : ℝ) : 0 < lossFactor η := lt_max_of_lt_left zero_lt_one

theorem factor_covers (η : ℝ) (he : 0 ≤ e) : e ≤ lossFactor η*e :=
  le_mul_of_one_le_left he (le_max_left _ _)

theorem rate_linear (hη : η ≠ 0) (he : 0 ≤ e) : rate η e ≤ lossFactor η*e := by
  rw [rate_formula hη he]
  apply (min_le_right ..).trans
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ he
  rcases le_total 1 |η| with h|h
  · have ht : 1 ≤ √|η| := by simpa using Real.sqrt_le_sqrt h
    exact (inv_le_one_of_one_le₀ ht).trans (le_max_left ..)
  have ht : |η| ≤ √|η| :=
    Real.le_sqrt_of_sq_le (by rw [pow_two]; exact mul_le_of_le_one_right (abs_nonneg _) h)
  have hu := one_div_le_one_div_of_le (abs_pos.mpr hη) ht
  rw [one_div,one_div] at hu
  exact hu.trans (le_max_right _ _)

end
end StructureCompetition.SignedGluing
