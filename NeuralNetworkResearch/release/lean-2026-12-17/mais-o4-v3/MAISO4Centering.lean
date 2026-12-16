import MAISO4ScaleLimits

/-! # Central moments under the exact sparse law -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q : ℝ}

def sigma (q : ℝ) := q/3-q^2/4
def kappa (q : ℝ) := q/4-q^2/2+q^3/4
def kurt (q : ℝ) := ∫ x, (x-q/2)^4 ∂coordinateLaw (1-q)

theorem mixed_power (hq : 0 ≤ q) (hu : q ≤ 1) (n : ℕ) (hn : 0 < n) :
    (∫ x, x^n ∂coordinateLaw (1-q)) = q/((n:ℝ)+1) := by
  rw [split_law (by linarith) (by linarith) (by fun_prop),zero_pow hn.ne',Upow]
  ring

theorem center_mean (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∫ x, (x-q/2) ∂coordinateLaw (1-q)) = 0 := by
  letI := coordinateLaw_probability (s:=1-q) (by linarith) (by linarith)
  rw [integral_sub (coordinate_integrable _ (f := fun x : ℝ => x) continuous_id) (integrable_const _),integral_const]
  simpa using sub_eq_zero.mpr (by simpa [one_add_one_eq_two] using mixed_power hq hu 1 (by decide) :
    (∫ x, x ∂coordinateLaw (1-q)) = q / 2)

theorem center_sq (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∫ x, (x-q/2)^2 ∂coordinateLaw (1-q)) = sigma q := by
  letI := coordinateLaw_probability (s:=1-q) (by linarith) (by linarith)
  simp_rw [show ∀ x : ℝ, (x-q/2)^2 = x^2-q*x^1+q^2/4 from fun x => by ring]
  rw [integral_add (coordinate_integrable _ (by fun_prop)) (integrable_const _),
    integral_sub (coordinate_integrable _ (by fun_prop)) (coordinate_integrable _ (by fun_prop)),
    integral_const_mul,integral_const,mixed_power hq hu 2 (by decide),
    mixed_power hq hu 1 (by decide)]
  norm_num [sigma]
  ring

theorem center_cube (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∫ x, (x-q/2)^3 ∂coordinateLaw (1-q)) = kappa q := by
  letI := coordinateLaw_probability (s:=1-q) (by linarith) (by linarith)
  simp_rw [show ∀ x : ℝ, (x-q/2)^3 = x^3-(3*q/2)*x^2+(3*q^2/4)*x^1-q^3/8 from
    fun x => by ring]
  rw [integral_sub (coordinate_integrable _ (by fun_prop)) (integrable_const _),
    integral_add (coordinate_integrable _ (by fun_prop)) (coordinate_integrable _ (by fun_prop)),
    integral_sub (coordinate_integrable _ (by fun_prop)) (coordinate_integrable _ (by fun_prop)),
    integral_const_mul,integral_const_mul,integral_const,
    mixed_power hq hu 3 (by decide),mixed_power hq hu 2 (by decide),mixed_power hq hu 1 (by decide)]
  norm_num [kappa]
  ring

theorem center_poly (hq : 0 ≤ q) (hu : q ≤ 1) (a b c d e : ℝ) :
    (∫ x, a+b*(x-q/2)+c*(x-q/2)^2+d*(x-q/2)^3+e*(x-q/2)^4 ∂coordinateLaw (1-q)) =
      a+c*sigma q + d*kappa q + e*kurt q := by
  letI := coordinateLaw_probability (s:=1-q) (by linarith) (by linarith)
  unfold kurt
  rw [integral_add (coordinate_integrable _ (by fun_prop)) (coordinate_integrable _ (by fun_prop)),
    integral_add (coordinate_integrable _ (by fun_prop)) (coordinate_integrable _ (by fun_prop)),
    integral_add (coordinate_integrable _ (by fun_prop)) (coordinate_integrable _ (by fun_prop)),
    integral_add (integrable_const _) (coordinate_integrable _ (by fun_prop)),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,integral_const,
    center_mean hq hu,center_sq hq hu,center_cube hq hu]
  simp

theorem center_two (hq : 0 ≤ q) (hu : q ≤ 1) (a b c : ℝ) :
    (∫ x, a+b*(x-q/2)+c*(x-q/2)^2 ∂coordinateLaw (1-q)) = a+c*sigma q := by
  simpa using center_poly hq hu a b c 0 0

theorem L_exact (hq : 0 ≤ q) (hu : q ≤ 1) {a g : ℝ} (ha : 0 < a) (hg : g < 0)
    (t b : ℝ) (he : ∀ x ∈ Icc (0:ℝ) 1,
      0 ≤ t*x+b ∧ g+(t*x+b) ≤ 0 ∧ 0 ≤ a+g+(t*x+b)) :
    let d := t*(q/2)+b
    L q a g t b = core q a g d + bb q a g d*t^2*sigma q +
      cc q a g d*t^3*kappa q + dd q a g*t^4*kurt q := by
  intro d
  rw [←center_poly hq hu _ (db q a g d*t) _ _ _]
  refine integral_congr_ae ?_
  filter_upwards [coordinateLaw_ae_unit (1-q)] with x hx
  obtain ⟨h₁,h₂,h₃⟩ := he x hx
  rw [core_exact hq hu ha hg h₁ h₂ h₃,
    show t*x+b = d+t*(x-q/2) by dsimp [d];ring,shift]
  ring

#print axioms center_poly
#print axioms L_exact

end
end MAIS.O4.Endpoint
