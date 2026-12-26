module
public import ShellLaw
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
open scoped BigOperators

/-- Strict one-sided lower bound in unnormalised finite-sample form; the zero sample
has zero contribution, so no generic-position/no-ties hypothesis enters. -/
theorem centered_fourth_tail {ι : Type*} (S : Finset ι) (X : ι → ℝ)
    (h0 : ∑i ∈ S, X i=0) :
    (∑i ∈ S, (X i)^2)^2 ≤ 4*((S.filter (fun i => 0<X i)).card:ℝ) * ∑i∈S, (X i)^4 := by
  classical
  let A := ∑i∈S, |X i|
  let B := ∑i∈S, (X i)^2
  let C := ∑i∈S, |X i|^3
  let Q := ∑i∈S, (X i)^4
  let P := ((S.filter (fun i => 0<X i)).card:ℝ)
  have hb : 0≤B := sum_nonneg (fun i _ => sq_nonneg _)
  have hq : 0≤Q := sum_nonneg (fun i _ => by positivity)
  have hp : 0≤P := Nat.cast_nonneg _
  have h2 : B^2 ≤ A*C := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun i _ => abs_nonneg _) (fun i _ => by positivity)
    intro i _
    rw [←pow_succ',show (3+1:ℕ)=2*2 by decide,pow_mul,sq_abs]
  have h3 : C^2 ≤ B*Q := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun i _ => sq_nonneg _) (fun i _ => by positivity)
    intro i _
    rw [←pow_mul,show (3*2:ℕ)=2*3 by decide,pow_mul,sq_abs]; ring_nf; rfl
  let Z := ∑i∈S, if 0<X i then X i else 0
  have hz : 2*Z=A := by
    have h (i : ι) : 2*(if 0<X i then X i else 0) = |X i| + X i := by
      split_ifs with hi
      · rw [abs_of_pos hi]; ring
      · rw [abs_of_nonpos (le_of_not_gt hi)]; ring
    simp only [Z,A,mul_sum,h,sum_add_distrib,h0,add_zero]
  have hP : Z^2 ≤ P*B := by
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (f:=fun i => if 0<X i then (1:ℝ) else 0) (g:=fun i => (X i)^2)
      (r:=fun i => if 0<X i then X i else 0)
      (fun i _ => by split_ifs <;> norm_num) (fun i _ => sq_nonneg _)
      (fun i _ => by split_ifs <;> simp)
    simpa only [Z,P,B,←sum_filter,sum_const,nsmul_eq_mul,mul_one] using h
  change B^2 ≤ 4*P*Q
  rcases hb.eq_or_lt with hb0|hb'
  · rw [←hb0]; nlinarith [mul_nonneg hp hq]
  have h4 : B^2*B^2 ≤ A^2*(B*Q) := calc
    _ ≤ (A*C)^2 := by nlinarith [pow_le_pow_left₀ (sq_nonneg B) h2 2]
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have hc : B^3 ≤ A^2 * Q := by
    apply le_of_mul_le_mul_right (a:=B) _ hb'
    nlinarith only [h4]
  have haz : A^2 ≤ 4*(P*B) := by rw [←hz]; nlinarith only [hP]
  apply le_of_mul_le_mul_right (a:=B) _ hb'
  nlinarith only [hc,mul_le_mul_of_nonneg_right haz hq]
end StructureCompetition.Angular.WeightedCube
