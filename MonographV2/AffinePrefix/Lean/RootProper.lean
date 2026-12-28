module
public import RootEquation

/-! The obstructing equation is affine of nonzero slope in the first
affected coefficient when the higher coefficients are fixed. -/
@[expose] public section
namespace MF25.ChapterSix.RootGeneral
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800

open Polynomial
open scoped Polynomial

variable {h n : ℕ}

theorem room (hh : 0 < h) (hn : 1 < n) : h+1 ≤ n*h :=
  by have := Nat.mul_le_mul_right h (show 2 ≤ n by omega); omega

theorem residue_difference {Y Z : ℝ[X]} (hh : 0 < h) (hn : 1 < n)
    (hy : Y.coeff (n*h) = 1) (hz : Z.coeff (n*h) = 1)
    (he : ∀ j, n*h-(h+1) < j → j ≤ n*h → Y.coeff j = Z.coeff j) :
    residue n h Y - residue n h Z =
      (Y.coeff (n*h-(h+1)) - Z.coeff (n*h-(h+1))) / (n:ℝ) := by
  have fit := room hh hn
  have hn' : 0 < n := by omega
  have fy := series_pow hn' (reversed_top hy)
  have fz := series_pow hn' (reversed_top hz)
  have eq := power_row (series_zero n (reversed (n*h) Y)) (series_zero n (reversed (n*h) Z)) n
    (h+1) (fun k hk => root_agree (series_zero n (reversed (n*h) Y))
      (series_zero n (reversed (n*h) Z)) hn' k (by
        intro j hj
        rw [fy,fz,reversed_coeff Y (by omega : j ≤ n*h),reversed_coeff Z (by omega : j ≤ n*h)]
        exact he _ (by omega) (by omega)))
  rw [fy,fz,reversed_coeff _ fit,reversed_coeff _ fit] at eq
  exact (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr ((mul_comm ..).trans eq.symm)

def shifted (h n : ℕ) := (X:ℝ[X])^(n*h) + X^(n*h-(h+1))

theorem shifted_head (hh : 0 < h) (hn : 1 < n) :
    (shifted h n).natDegree = n*h ∧ (shifted h n).coeff (n*h) = 1 := by
  have hi : n*h-(h+1) < n*h := by have := room hh hn;omega
  constructor
  · rw [shifted,natDegree_add_eq_left_of_natDegree_lt (by simpa using hi),natDegree_X_pow]
  rw [shifted,coeff_add,coeff_X_pow,coeff_X_pow,ite_eq_left rfl,ite_eq_right (by omega),add_zero]

theorem monomial_zero (h : ℕ) (hn : 0 < n) : residue n h (X^(n*h)) = 0 := by
  have e : reversed (n*h) (X^(n*h)) = 1 := by
    rw [reversed,reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero,Polynomial.coe_one]
  rw [residue,e]
  have ht : PowerSeries.coeff 0 (1 : PowerSeries ℝ) = 1 := by simp
  have he : series n (1 : PowerSeries ℝ) = 1 :=
    PowerSeries.ext fun k => root_agree (series_zero n _) ht hn k
      (by rw [series_pow hn ht,one_pow]; simp)
  rw [he,PowerSeries.coeff_one,ite_eq_right (by omega)]

theorem shifted_value (hh : 0 < h) (hn : 1 < n) :
    residue n h (shifted h n) = 1/(n:ℝ) := by
  have hi : n*h-(h+1) < n*h := by have := room hh hn;omega
  have same (j : ℕ) (hj : n*h-(h+1) < j) (_ : j ≤ n*h) :
      (shifted h n).coeff j = ((X:ℝ[X])^(n*h)).coeff j := by
    rw [shifted,coeff_add,coeff_X_pow,coeff_X_pow,ite_eq_right (Ne.symm hj.ne),add_zero]
  have e := residue_difference hh hn (shifted_head hh hn).2 (by simp) same
  rw [monomial_zero h (by omega),sub_zero,shifted,coeff_add,add_sub_cancel_left,
    coeff_X_pow,ite_eq_left rfl] at e
  exact e

theorem equation_nonzero (hh : 0 < h) (hn : 1 < n) : equation n h ≠ 0 := by
  intro he
  have test := equation_value n h (shifted_head hh hn).1.le
  rw [he,map_zero,shifted_value hh hn] at test
  have hn' : (n:ℝ) ≠ 0 := by positivity
  exact (one_div_ne_zero hn') test.symm

#print axioms residue_difference
#print axioms equation_nonzero
end
end MF25.ChapterSix.RootGeneral
