import MAISO4Primitive

/-! # One analytic under-estimator for both sides of the moving partner cutoff
The agreement region reaches every nearby positive-bias antipodal pair. -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q a g b : ℝ}

def base (a b : ℝ) := (a-1)^2/3+(a-1)*b+b^2
def v0 (a g b : ℝ) :=
  base a b+(a-1)*g/2+g*b+g^2/3+J a*(g+b)^4/(4*g)
def u0 (g b : ℝ) := -b^3/(3*g)
def core (q a g b : ℝ) :=
  (1-q)^2*b^2+q*(1-q)*(base a b + u0 g b)+q^2*v0 a g b

theorem H_eq (hg : g < 0) (ht : g+b ≤ 0) : H g b = u0 g (relu b) := by
  unfold H u0
  rw [trunc_uniform 2 (by decide) hg.ne]
  rw [show relu (g+b) = 0 by exact max_eq_left ht]
  norm_num

theorem core_integral (hg : g < 0) (ht : g+b ≤ 0) (a : ℝ) :
    (∫ y, phi a (g*y+b) ∂coordinateLaw 0) =
      v0 a g b - J a * relu (-b)^4/(4*g) := by
  have hev : ∀ y : ℝ, phi a (g*y+b) = base a b + ((a-1)*g+2*g*b)*y^1 +
      g^2*y^2 - J a*(relu ((-g)*y+(-b)))^3 := by
    intro y
    unfold phi base relu
    rw [show -g*y+ -b = -(g*y+b) by ring]
    rcases le_total 0 (g*y+b) with h|h
    · rw [min_eq_right h,max_eq_left (neg_nonpos.mpr h)]
      ring
    · rw [min_eq_left h,max_eq_right (neg_nonneg.mpr h)]
      ring
  letI := coordinateLaw_probability (s:=0) le_rfl zero_le_one
  simp_rw [hev]
  rw [integral_sub (coordinate_integrable _ (by fun_prop))
      (coordinate_integrable _ (by unfold relu; fun_prop)),
    integral_add (coordinate_integrable _ (by fun_prop)) (coordinate_integrable _ (by fun_prop)),
    integral_add (integrable_const _) (coordinate_integrable _ (by fun_prop)),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const,Upow,Upow,
    trunc_uniform 3 (by decide) (neg_ne_zero.mpr hg.ne),
    show relu (-g + -b) = -g + -b by exact max_eq_right (by linarith)]
  unfold v0
  norm_num
  field_simp
  ring

theorem V_floor (ha : 0 < a) (hg : g < 0) (ht : g+b ≤ 0) : v0 a g b ≤ V a g b := by
  refine le_trans ?_ (integral_mono
    (coordinate_integrable 0 (f := fun y => phi a (g*y+b)) (by unfold phi; fun_prop))
    (coordinate_integrable _ (by fun_prop)) ?_)
  · rw [core_integral hg ht]
    have hn : J a * relu (-b)^4/(4*g) ≤ 0 := div_nonpos_of_nonneg_of_nonpos
      (by unfold J; positivity) (by linarith)
    linarith only [hn]
  · intro y
    dsimp only
    rw [U_eq ha]
    have hj : 0 ≤ J a := by unfold J; positivity
    have hr : 0 ≤ relu (-a-(g*y+b)) := le_max_left _ _
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem V_exact (ha : 0 < a) (hg : g < 0) (hb : 0 ≤ b) (ht : g+b ≤ 0)
    (he : 0 ≤ a+g+b) : V a g b = v0 a g b := by
  unfold V
  have hh := core_integral hg ht a
  rw [show relu (-b) = 0 by exact max_eq_left (by linarith)] at hh
  norm_num at hh
  refine Eq.trans ?_ hh
  refine integral_congr_ae ?_
  filter_upwards [coordinateLaw_ae_unit 0] with y hy
  exact U_exact ha (by nlinarith [hy.2])

theorem core_exact (hq : 0 ≤ q) (hu : q ≤ 1) (ha : 0 < a) (hg : g < 0)
    (hb : 0 ≤ b) (ht : g+b ≤ 0) (he : 0 ≤ a+g+b) : T q a g b = core q a g b := by
  rw [T_eq hq hu,H_eq hg ht,V_exact ha hg hb ht he,R,U_exact ha (by linarith),
    phi,min_eq_right hb,show relu b = b by exact max_eq_right hb]
  unfold core base
  ring

#print axioms V_floor
#print axioms core_exact

end
end MAIS.O4.Endpoint
