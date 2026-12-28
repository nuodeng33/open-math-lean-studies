import StructureCompetition.Physical45.PackedReadout
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! At a double zero position the arm agrees with its linear readout
to first order. Only the first jet of the thirteen coordinates is needed. -/
namespace StructureCompetition.Physical45.Radial
open Polynomial Marks45
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 5200

private theorem rowN_diff (w : Eleven) (i : ℕ) :
    Differentiable ℝ (fun p : Thirteen × ℝ => rowN w p.1 i) := by
  unfold rowN
  fun_prop

private theorem rowM_diff (w : Eleven) (i : ℕ) :
    Differentiable ℝ (fun p : Thirteen × ℝ => rowM w p.1 i) := by
  unfold rowM
  fun_prop

private theorem mulN_diff (w : Eleven) (i : ℕ) (a : Thirteen → ℕ → ℝ)
    (ha : ∀ j, Differentiable ℝ (fun p : Thirteen × ℝ => a p.1 j)) :
    Differentiable ℝ (fun p : Thirteen × ℝ => mulN w p.1 (a p.1) i) := by
  have h (j : ℕ) : Differentiable ℝ (fun p : Thirteen × ℝ =>
      if j ≤ i then a p.1 (i-j) else 0) := by
    by_cases hj : j ≤ i
    · simpa only [ite_eq_left hj] using ha (i-j)
    simp only [ite_eq_right hj]
    exact differentiable_const _
  have ev (u : Fin 13) : Differentiable ℝ (fun p : Thirteen × ℝ => p.1 u) := by fun_prop
  exact ((((((((differentiable_const (1 : ℝ)).mul (h 2)).add
    ((differentiable_const (w 0 : ℝ)).mul (h 13))).add
    ((differentiable_const (w 3 : ℝ)).mul (h 25))).add
    ((differentiable_const (w 6 : ℝ)).mul (h 36))).add
    ((ev 1).mul (h 1))).add
    ((ev 3).mul (h 12))).add
    ((ev 5).mul (h 24)))

private theorem mulM_diff (w : Eleven) (i : ℕ) (a : Thirteen → ℕ → ℝ)
    (ha : ∀ j, Differentiable ℝ (fun p : Thirteen × ℝ => a p.1 j)) :
    Differentiable ℝ (fun p : Thirteen × ℝ => mulM w p.1 (a p.1) i) := by
  have h (j : ℕ) : Differentiable ℝ (fun p : Thirteen × ℝ =>
      if j ≤ i then a p.1 (i-j) else 0) := by
    by_cases hj : j ≤ i
    · simpa only [ite_eq_left hj] using ha (i-j)
    simp only [ite_eq_right hj]
    exact differentiable_const _
  have ev (u : Fin 13) : Differentiable ℝ (fun p : Thirteen × ℝ => p.1 u) := by fun_prop
  exact (((((((((((differentiable_const (1 : ℝ)).mul (h 3)).add
    ((differentiable_const (w 1 : ℝ)).mul (h 14))).add
    ((differentiable_const (w 2 : ℝ)).mul (h 13))).add
    ((differentiable_const (w 4 : ℝ)).mul (h 26))).add
    ((differentiable_const (w 5 : ℝ)).mul (h 25))).add
    ((differentiable_const (w 6 + w 3*w 1 + w 0*w 4 - 2*w 0*w 3 : ℝ)).mul (h 37))).add
    ((differentiable_const (w 7 : ℝ)).mul (h 36))).add
    (((differentiable_const (1/2 : ℝ)).mul (ev 2)).mul (h 1))).add
    (((differentiable_const (1/2 : ℝ)).mul (ev 4)).mul (h 12))).add
    (((differentiable_const (1/2 : ℝ)).mul (ev 6)).mul (h 24)))

theorem arm_joint_diff (w : Eleven) (i : ℕ) :
    Differentiable ℝ (fun p : Thirteen × ℝ => arm w p.1 p.2 i) := by
  have hside : Differentiable ℝ (fun p : Thirteen × ℝ => side w p.1 i) := by
    unfold side
    have ev (u : Fin 13) : Differentiable ℝ (fun p : Thirteen × ℝ => p.1 u) := by fun_prop
    have h0 : Differentiable ℝ (fun p : Thirteen × ℝ => if i = 0 then p.1 10 else 0) := by
      by_cases hi : i = 0
      · simpa only [ite_eq_left hi] using ev 10
      simp only [ite_eq_right hi]
      exact differentiable_const _
    exact ((((((ev 7).mul_const (rowT w i)).add ((ev 8).mul_const (rowH w i))).add
      ((ev 9).mul_const (if i = 1 then 1 else 0))).add h0).add
      ((ev 11).mul_const (if i = 12 then 1 else 0))).add
      ((ev 12).mul_const (if i = 24 then 1 else 0))
  have h₁ := mulN_diff w i (rowN w) (rowN_diff w)
  have h₂ := mulN_diff w i (rowM w) (rowM_diff w)
  have h₃ := mulM_diff w i (rowM w) (rowM_diff w)
  unfold arm
  exact ((((by fun_prop : Differentiable ℝ (fun p : Thirteen × ℝ => p.1 0)).mul h₁).add h₂).add
    (differentiable_snd.mul h₃)).add hside

private theorem cubic_jet (c t r s : ℝ) :
    HasDerivAt (fun v : ℝ => c + v*t + v^2*(r+v*s)) t 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  have d := ((h.mul_const t).const_add c).add ((h.pow 2).mul ((h.mul_const s).const_add r))
  simpa only [Pi.pow_apply,one_mul,Nat.cast_ofNat,show 2-1 = (1:ℕ) from rfl,pow_one,mul_zero,zero_mul,
    zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using! d

set_option maxHeartbeats 1600000 in
theorem arm_interpolate_derivative (z : Marks45.Chart)
    (h₁ : z.2.2.2.1 = 0) (h₂ : z.2.2.2.2 = 0) (n : ℕ) :
    HasDerivAt (fun v => arm z.1 (interpolate z v) v n)
      (hi z n + z.1 8 * lo z n) 0 := by
  let r := (P₂ X (X^12) z).coeff n
  let s := (P₃ X (X^12) z).coeff n
  let t := hi z n + z.1 8 * lo z n
  have eq : (fun v => arm z.1 (interpolate z v) v n) =
      (fun v : ℝ => lo z n + v*t + v^2*(r+v*s)) := by
    funext v
    rw [←arm_eq,reduce_cubic,h₁,h₂,zero_mul,sub_zero,add_zero,add_zero]
    simp only [coeff_add,coeff_C_mul]
    rfl
  rw [eq]
  exact cubic_jet (lo z n) t r s

theorem arm_ray_derivative (z : Marks45.Chart)
    (h₁ : z.2.2.2.1 = 0) (h₂ : z.2.2.2.2 = 0) (a : ℝ → Thirteen)
    (ha : HasDerivAt a z.2.2.1 0) (hz : a 0 = z.2.1) (n : ℕ) :
    HasDerivAt (fun v => arm z.1 (a v) v n) (hi z n + z.1 8 * lo z n) 0 := by
  have g : HasDerivAt (interpolate z) z.2.2.1 0 := by
    have g' := ((hasDerivAt_id' (0:ℝ)).smul_const z.2.2.1).const_add z.2.1
    rw [one_smul] at g'
    exact g'
  have f := (arm_joint_diff z.1 n (z.2.1,0)).hasFDerivAt
  have d := f.comp_hasDerivAt_of_eq 0 (g.prodMk (hasDerivAt_id' (0:ℝ)))
    (by simp [interpolate])
  have e := d.unique (arm_interpolate_derivative z h₁ h₂ n)
  have da := f.comp_hasDerivAt_of_eq 0 (ha.prodMk (hasDerivAt_id' (0:ℝ)))
    (by simp [hz])
  rw [e] at da
  exact da

#print axioms arm_joint_diff
#print axioms arm_interpolate_derivative
#print axioms arm_ray_derivative
end
end StructureCompetition.Physical45.Radial
