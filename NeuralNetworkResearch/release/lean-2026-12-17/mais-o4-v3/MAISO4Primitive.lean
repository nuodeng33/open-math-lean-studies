import MAISO4Three
/-! # Closed univariate scalar formulae and a quadratic localization estimate -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

open scoped Interval
variable {a z g b : ℝ}
def J (a : ℝ) := (a+1)/(3*a^2)
def phi (a z : ℝ) := (a-1)^2/3 + (a-1)*z + z^2 + J a * (min z 0)^3

theorem Upow (n : ℕ) :
    (∫ x, x^n ∂coordinateLaw 0) = 1/((n:ℝ)+1) := by
  rw [integral_coordinateLaw le_rfl zero_le_one (by fun_prop),integral_pow]
  simp

theorem U_eq (ha : 0 < a) (z : ℝ) :
    U a z = phi a z + relu (-a-z)^2/a + J a * relu (-a-z)^3 := by
  unfold U phi J
  simp_rw [show ∀ x : ℝ, (x-relu (a*x+z))^2 =
    x^2 - 2*(x*relu (a*x+z)) + relu (a*x+z)^2 from fun _ => by ring]
  rw [integral_add (coordinate_integrable _ (by unfold relu; fun_prop))
      (coordinate_integrable _ (by unfold relu; fun_prop)),
    integral_sub (coordinate_integrable _ (by fun_prop))
      (coordinate_integrable _ (by unfold relu; fun_prop)),
    integral_const_mul,Upow,own_uniform ha.ne',trunc_uniform 2 (by decide) ha.ne']
  norm_num
  unfold relu
  rcases le_total 0 z with h|h
  · rw [min_eq_right h,max_eq_right (by linarith : 0 ≤ a+z),max_eq_right h,
      max_eq_left (by linarith : -a-z ≤ 0)]
    field_simp
    ring
  rw [min_eq_left h,max_eq_left h]
  rcases le_total 0 (a+z) with e|e
  · rw [max_eq_right e,max_eq_left (by linarith : -a-z ≤ 0)]
    field_simp
    ring
  · rw [max_eq_left e,max_eq_right (by linarith : 0 ≤ -a-z)]
    field_simp
    ring

theorem U_exact (ha : 0 < a) (hz : 0 ≤ a+z) : U a z = phi a z := by
  rw [U_eq ha,relu,max_eq_left (by linarith : -a-z ≤ 0)]
  ring

theorem H_pos (hg : 0 < g) : H g 0 = g^2/3 := by
  unfold H
  rw [trunc_uniform 2 (by decide) hg.ne']
  norm_num [relu,max_eq_right hg.le]
  field_simp

theorem H_zero (h : H g 0 = 0) : g ≤ 0 := by
  by_contra! hg
  rw [H_pos hg] at h
  exact (show 0 < g^2/3 by positivity).ne' h

theorem V_eq (hg : -1 ≤ g) (h : g ≤ 0) : V 1 g 0 = (2+g)*g^2/6 := by
  have he : V 1 g 0 = ∫ y, g^2*y^2 + (2*g^3/3)*y^3 ∂coordinateLaw 0 := by
    refine integral_congr_ae ?_
    filter_upwards [coordinateLaw_ae_unit 0] with y hy
    have h₁ : g ≤ g*y := by nlinarith [hy.2]
    have h₂ := mul_nonpos_of_nonpos_of_nonneg h hy.1
    rw [add_zero,U_exact zero_lt_one (by linarith),phi,J,min_eq_left h₂]
    ring
  rw [he,integral_add (coordinate_integrable _ (by fun_prop))
    (coordinate_integrable _ (by fun_prop)),integral_const_mul,integral_const_mul,Upow,Upow]
  norm_num
  ring

theorem tail_bound (u v : ℝ) :
    (u^2+v^2)/256 ≤ ∫ x in (1/2:ℝ)..1, (u*x+v)^2 := by
  rw [show (fun x : ℝ => (u*x+v)^2) =
    (fun x : ℝ => u^2*x^2 + (2*u*v)*x + v^2) by funext x; ring]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  norm_num
  nlinarith only [sq_nonneg (v+3*u/4),sq_nonneg (v+3*u/2),sq_nonneg u]

theorem U_tiny {A b : ℝ} (hA : 0 ≤ A) (hu : U A b < 1/24) :
    ((A-1)^2+b^2)/256 ≤ U A b := by
  have hc : Continuous (fun t => (t - relu (A*t+b))^2) := by unfold relu; fun_prop
  unfold U at hu ⊢
  rw [integral_coordinateLaw le_rfl zero_le_one hc] at hu ⊢
  norm_num only [zero_mul,zero_add,sub_zero,one_mul] at hu ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (1/2)) (hc.intervalIntegrable (1/2) 1)] at hu ⊢
  have hn (u v : ℝ) (huv : u ≤ v) : 0 ≤ ∫ t in u..v, (t - relu (A*t+b))^2 :=
    intervalIntegral.integral_nonneg_of_forall huv (fun _ => sq_nonneg _)
  rcases le_or_gt 0 (A*(1/2)+b) with h | h
  · have he : (∫ x in (1/2:ℝ)..1, (x - relu (A*x+b))^2) = ∫ x in (1/2:ℝ)..1, ((A-1)*x+b)^2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (1:ℝ)/2 ≤ 1)] at hx
      have h₀ : 0 ≤ A*x+b := by linarith [mul_le_mul_of_nonneg_left hx.1 hA]
      simp only [relu,max_eq_right h₀]
      ring
    rw [he] at hu ⊢
    have he' := tail_bound (A-1) b
    linarith only [he',hu,hn 0 (1/2) (by norm_num)]
  · have he : (∫ x in (0:ℝ)..1/2, (x - relu (A*x+b))^2) = ∫ x in (0:ℝ)..1/2, x^2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
      have h₀ : A*x+b ≤ 0 := by linarith [mul_le_mul_of_nonneg_left hx.2 hA]
      simp only [relu,max_eq_left h₀,sub_zero]
    rw [he,integral_pow] at hu
    norm_num at hu
    linarith [hn (1/2) 1 (by norm_num)]


#print axioms U_eq
#print axioms V_eq
#print axioms U_tiny

end
end MAIS.O4.Endpoint
