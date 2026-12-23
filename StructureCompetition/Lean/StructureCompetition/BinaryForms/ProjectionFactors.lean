module

public import StructureCompetition.BinaryForms.ProjectionMVT

/-! Separate the angular product, the falling factorial and the residual radial power. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d m : ℕ} {s t y : ℝ}

def sineList (s : ℝ) (J : List ℝ) := (J.map (fun a => sin (s-a))).prod

theorem projection_factors (ε s : ℝ) (J : List ℝ) :
    ((shiftList ε J).map (coordAt s)).prod=ε^J.length*sineList s J := by
  induction J with
  | nil => simp [shiftList,sineList]
  | cons a J ih =>
    simp only [shiftList,List.map_cons,List.prod_cons,shifted_projection] at *
    rw [ih]
    simp only [sineList,List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    ring

theorem factorial_mesh (h : 280*m<d) :
    (1/4:ℝ)^(2*m)≤(d.descFactorial (2*m):ℝ)*meshWidth d^(2*m) := by
  have hd : 0<d := by omega
  have hv : 2*m≤d+1 := by omega
  have hm : 280*(m:ℝ)<d := by exact_mod_cast h
  have ht : (1/4:ℝ)≤((d+1-2*m:ℕ):ℝ)*meshWidth d := by
    rw [meshWidth,Nat.cast_sub hv,←mul_div_assoc,le_div_iff₀ (by positivity)]
    push_cast
    linarith only [hm,Nat.cast_nonneg m (α := ℝ)]
  have hh := pow_le_pow_left₀ (by norm_num) ht (2*m)
  rw [mul_pow] at hh
  apply hh.trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_sub_le_descFactorial d (2*m))
    (pow_nonneg (mesh_pos hd).le _)

theorem residual_power (d m : ℕ) (ht : |s-t|≤8/100) (hy : |y-cos (t-s)|≤1/280) :
    (99/100:ℝ)^d≤|y|^(d-2*m) := by
  rw [abs_sub_comm] at ht
  have hs : (t-s)^2≤(8/100:ℝ)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hh : 99/100≤|y| := by
    linarith only [hs,Real.one_sub_sq_div_two_le_cos (x := t-s),
      (abs_le.mp hy).1,le_abs_self y]
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le d (2*m))).trans
    (pow_le_pow_left₀ (by norm_num) hh _)

theorem projection_log (h : 280*m<d) :
    exp (-54*d/1000)≤(1/400:ℝ)^(2*m)*(99/100:ℝ)^d := by
  have hm : 280*(m:ℝ)<d := by exact_mod_cast h
  have hl : -6≤log (1/400) := by
    rw [one_div,Real.log_inv,show (400:ℝ)=2^2*10^2 by norm_num,Real.log_mul (by positivity)
      (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9,log_ten_small]
  have hr : -11/1000≤log (99/100) := by
    exact le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<99/100))
  rw [←Real.le_log_iff_exp_le (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]
  push_cast
  linarith only [hm,Nat.cast_nonneg d (α := ℝ),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m),mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg d)]

end
end StructureCompetition.BinaryForms
