module

public import StructureCompetition.BinaryForms.Grid
public import Mathlib.Data.Nat.Choose.Central

/-! The constant sum of even powers on the grid, obtained by comparing its zeroth and second coefficients. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real
variable {N n : ℕ}

theorem radial_coeff_zero (n : ℕ) : (radial n).coeff 0=1 := by
  rw [radial,coeff_zero_eq_eval_zero]
  simp

theorem radial_coeff_two (n : ℕ) : (radial n).coeff 2=n := by
  induction n with
  | zero => rw [radial,pow_zero,coeff_one];norm_num
  | succ n ih =>
    have he : radial (n+1)=radial n+X^2*radial n := by unfold radial;rw [pow_succ];ring
    rw [he,coeff_add,ih,coeff_X_pow_mul _ 2 0,radial_coeff_zero,Nat.cast_succ]

theorem moment_cos (h : 2*n<N) :
    moment n N=∑ j ∈ Finset.range N, cos (sample N j)^(2*n) := by
  have e := congrArg (fun P : ℝ[X] => P.coeff 0) (sample_identity h)
  simp only [sampleSum,finsetSum_coeff,atom_coeff,smul_eq_C_mul,coeff_C_mul,radial_coeff_zero,
    Nat.sub_zero,pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one] at e
  exact e.symm

theorem moment_two (h : 2*(n+1)<N) :
    ((2*(n+1)).choose 2:ℝ) * (moment n N-moment (n+1) N) = moment (n+1) N*(n+1) := by
  have e := congrArg (fun P : ℝ[X] => P.coeff 2) (sample_identity h)
  simp only [sampleSum,finsetSum_coeff,atom_coeff,smul_eq_C_mul,coeff_C_mul,radial_coeff_two,
    Nat.cast_add,Nat.cast_one] at e
  refine Eq.trans ?_ e
  rw [moment_cos (show 2*n<N by omega),moment_cos h,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show 2*(n+1)-2=2*n by omega,show 2*(n+1)=2*n+2 by omega,pow_add]
  have id := congrArg (fun a => a*cos (sample N j)^(2*n)*((2*n+2).choose 2:ℝ))
    (cos_sq_add_sin_sq (sample N j))
  linarith only [id]

theorem half_choose (n : ℕ) : (2*(n+1)).choose 2=(n+1)*(2*n+1) := by
  have h := Nat.choose_succ_right_eq (2*(n+1)) 1
  rw [Nat.choose_one_right,show 2*(n+1)-1=2*n+1 by omega] at h
  linarith only [h]

theorem moment_rec (h : 2*(n+1)<N) :
    2*((n:ℝ)+1)*moment (n+1) N=(2*n+1)*moment n N := by
  have e := moment_two h
  rw [half_choose] at e
  push_cast at e
  apply mul_left_cancel₀ (by positivity : (n:ℝ)+1≠0)
  linarith only [e]

theorem moment_exact (h : 2*n<N) :
    moment n N * 2^(2*n) = N * (Nat.centralBinom n:ℝ) := by
  induction n with
  | zero =>
    rw [moment_cos h]
    simp
  | succ n ih =>
    have e := congrArg (fun a : ℕ => (a:ℝ)) (Nat.succ_mul_centralBinom_succ n)
    push_cast at e
    rw [show 2*(n+1)=2*n+2 by omega,pow_add]
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+1≠0)
    linarith only [congrArg (fun z : ℝ => 2*z*2^(2*n)) (moment_rec h),
      congrArg (fun z : ℝ => (2*n+1)*z) (ih (by omega)),
      congrArg (fun z : ℝ => N*z) e]

end
end StructureCompetition.BinaryForms
