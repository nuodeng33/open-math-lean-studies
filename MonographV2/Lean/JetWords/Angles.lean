import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.Complex.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Chapter 6, §6.8. We work in the Euclidean real plane represented by ℂ.
The objective is the inner-product angle to directions of the cone.
-/
namespace JetWords.Planar
open Set InnerProductGeometry
open scoped Real
noncomputable section
set_option maxHeartbeats 1300000

def slopes : Set ℂ := {z | |z.im| ≤ |z.re|}
def vertical : Set ℂ := {z | z.re = 0}

def deviations (K : Set ℂ) (x : ℂ) : Set ℝ :=
  {r | ∃ y ∈ K, ‖y‖ = 1 ∧ angle x y = r}

def worst (K : Set ℂ) (r : ℝ) : Prop :=
  IsGreatest {a | ∃ x : ℂ, ‖x‖ = 1 ∧ sInf (deviations K x) = a} r

theorem worst_of_bounds (K : Set ℂ) (r : ℝ)
    (upper : ∀ x : ℂ, ‖x‖ = 1 → ∃ y ∈ K, ‖y‖ = 1 ∧ angle x y ≤ r)
    (lower : ∃ x : ℂ, ‖x‖ = 1 ∧ ∀ y ∈ K, ‖y‖ = 1 → r ≤ angle x y) :
    worst K r := by
  have low (x : ℂ) : BddBelow (deviations K x) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, _, rfl⟩
    exact angle_nonneg _ _
  have hub (x : ℂ) (hx : ‖x‖ = 1) : sInf (deviations K x) ≤ r := by
    obtain ⟨y, hy, hu, hxy⟩ := upper x hx
    exact (csInf_le (low x) (show angle x y ∈ deviations K x from ⟨y, hy, hu, rfl⟩)).trans hxy
  constructor
  · obtain ⟨x, hx, hb⟩ := lower
    obtain ⟨y, hy, hu, _⟩ := upper x hx
    refine ⟨x, hx, le_antisymm (hub x hx) (le_csInf ⟨angle x y, y, hy, hu, rfl⟩ ?_)⟩
    rintro _ ⟨z, hz, hz', rfl⟩
    exact hb z hz hz'
  · rintro _ ⟨x, hx, rfl⟩
    exact hub x hx

private theorem circle {x : ℂ} : ‖x‖ = 1 ↔ x.re ^ 2 + x.im ^ 2 = 1 := by
  have h : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  constructor
  · intro hx
    rw [← h, hx, one_pow]
  · intro hx
    nlinarith [norm_nonneg x]

private theorem scalar {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.cos (angle x y) = y.re * x.re + y.im * x.im := by
  rw [cos_angle, hx, hy, one_mul, div_one, Complex.inner,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]

private def sgn (u : ℝ) : ℝ := if u < 0 then -1 else 1

private theorem signed (u : ℝ) : sgn u * u = |u| := by
  unfold sgn
  split
  · rename_i hu
    rw [abs_of_neg hu, neg_one_mul]
  · rename_i hu
    rw [abs_of_nonneg (not_lt.mp hu), one_mul]

private theorem sign_sq (u : ℝ) : sgn u ^ 2 = 1 := by
  unfold sgn
  split <;> norm_num

private def pole (x : ℂ) : ℂ := ⟨0, sgn x.im⟩
private def diag (x : ℂ) : ℂ := ⟨sgn x.re * (√2/2), sgn x.im * (√2/2)⟩

private theorem pole_unit (x : ℂ) : ‖pole x‖ = 1 := by
  rw [circle]
  change (0 : ℝ)^2 + sgn x.im ^ 2 = 1
  rw [sign_sq]
  norm_num

private theorem diag_unit (x : ℂ) : ‖diag x‖ = 1 := by
  rw [circle]
  change (sgn x.re * (√2/2))^2 + (sgn x.im * (√2/2))^2 = (1 : ℝ)
  rw [mul_pow, mul_pow, sign_sq, sign_sq, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem diag_mem (x : ℂ) : diag x ∈ slopes := by
  change |sgn x.im * (√2/2)| ≤ |sgn x.re * (√2/2)|
  apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs, sq_abs, mul_pow, mul_pow, sign_sq, sign_sq]

private theorem pole_cos {x : ℂ} (hx : ‖x‖ = 1) :
    Real.cos (angle x (pole x)) = |x.im| := by
  rw [scalar hx (pole_unit x)]
  change 0 * x.re + sgn x.im * x.im = |x.im|
  rw [zero_mul, zero_add, signed]

private theorem quarter_sq : (√2 / 2 : ℝ) ^ 2 = 1/2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem quarter_mem : π / 4 ∈ Icc (0:ℝ) π :=
  ⟨by positivity, by linarith [Real.pi_pos]⟩

private theorem pole_le {x : ℂ} (hx : ‖x‖ = 1) (h : x ∉ slopes) :
    angle x (pole x) ≤ π / 4 := by
  refine (Real.strictAntiOn_cos.le_iff_ge quarter_mem
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩).mp ?_
  rw [pole_cos hx, Real.cos_pi_div_four]
  apply (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp
  have he : |x.re| < |x.im| := not_le.mp h
  have hh := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr he.le
  rw [sq_abs, sq_abs] at hh
  rw [quarter_sq, sq_abs]
  linarith [circle.mp hx]

private theorem all_vertical {x y : ℂ} (hy : y ∈ vertical) (hu : ‖y‖ = 1) :
    Real.cos (angle x y) * ‖x‖ ≤ |x.im| := by
  have h : y.re = 0 := hy
  have hv := circle.mp hu
  rw [h, zero_pow (by decide : 2 ≠ 0), zero_add] at hv
  have heq : |y.im| = 1 := by
    have : |y.im|^2 = 1 := by rw [sq_abs,hv]
    nlinarith [abs_nonneg y.im]
  have inner := cos_angle_mul_norm_mul_norm x y
  rw [hu, mul_one, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    h, zero_mul, mul_neg, sub_neg_eq_add, zero_add] at inner
  rw [inner, ← one_mul |x.im|, ← heq, ← abs_mul]
  exact le_abs_self _

private theorem vertical_lower {x y : ℂ} (hx : ‖x‖ = 1) (hs : x ∈ slopes)
    (hy : y ∈ vertical) (hu : ‖y‖ = 1) : π / 4 ≤ angle x y := by
  refine (Real.strictAntiOn_cos.le_iff_ge
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩ quarter_mem).mp ?_
  have h := all_vertical (x := x) hy hu
  rw [hx, mul_one] at h
  refine h.trans ?_
  rw [Real.cos_pi_div_four]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  have hh := (sq_le_sq₀ (abs_nonneg x.im) (abs_nonneg x.re)).mpr hs
  rw [sq_abs, sq_abs] at hh
  rw [sq_abs, quarter_sq]
  linarith [circle.mp hx]

private theorem split_angle {x : ℂ} (hx : ‖x‖ = 1) (h : x ∉ slopes) :
    angle x (diag x) = π / 4 - angle x (pole x) := by
  have hp := pole_le hx h
  have h₀ := angle_nonneg x (pole x)
  have hs : Real.sin (angle x (pole x)) = |x.re| := by
    have hsq := Real.sin_sq_add_cos_sq (angle x (pole x))
    rw [pole_cos hx, sq_abs] at hsq
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi h₀ (angle_le_pi _ _)
    have hs' : Real.sin (angle x (pole x)) ^ 2 = |x.re|^2 := by
      rw [sq_abs]
      linarith [circle.mp hx]
    exact (sq_eq_sq₀ hn (abs_nonneg _)).mp hs'
  apply Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨sub_nonneg.mpr hp, by linarith [Real.pi_pos]⟩
  rw [scalar hx (diag_unit x), Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four,
    pole_cos hx, hs]
  change sgn x.re * (√2 / 2) * x.re + sgn x.im * (√2 / 2) * x.im = _
  rw [← signed x.im, ← signed x.re]
  ring

private theorem self_direction {x : ℂ} (hx : ‖x‖ = 1) : angle x x = 0 := by
  refine angle_self ?_
  intro h
  rw [h, norm_zero] at hx
  exact zero_ne_one hx

/-- Without the vertical direction, the vertical unit vector is extremal. -/
theorem slope_radius : worst slopes (π / 4) := by
  apply worst_of_bounds
  · intro x hx
    by_cases h : x ∈ slopes
    · exact ⟨x, h, hx, (self_direction hx).le.trans quarter_mem.1⟩
    · refine ⟨diag x, diag_mem x, diag_unit x, ?_⟩
      rw [split_angle hx h]
      exact sub_le_self _ (angle_nonneg _ _)
  · refine ⟨Complex.I, Complex.norm_I, ?_⟩
    intro y h hy
    rw [angle_comm]
    exact vertical_lower hy h rfl Complex.norm_I

/-- The angular distance from the bisector of the uncovered arc to the
positive vertical axis is π/8. It has norm one even before normalization. -/
private theorem bisector :
    ∃ x : ℂ, ‖x‖ = 1 ∧ angle x Complex.I = π / 8 ∧
      ∀ y ∈ vertical, ‖y‖ = 1 → π / 8 ≤ angle x y := by
  let x : ℂ := ⟨Real.sin (π / 8), Real.cos (π / 8)⟩
  have hx : ‖x‖ = 1 := circle.mpr (Real.sin_sq_add_cos_sq _)
  have hm : π / 8 ∈ Icc (0:ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hc : 0 ≤ Real.cos (π / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hI : angle x Complex.I = π / 8 := by
    apply Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ hm
    rw [scalar hx Complex.norm_I, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  refine ⟨x, hx, hI, ?_⟩
  intro y hy hu
  refine (Real.strictAntiOn_cos.le_iff_ge
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩ hm).mp ?_
  have h := all_vertical (x := x) hy hu
  have he : |x.im| = Real.cos (π / 8) := abs_of_nonneg hc
  rwa [hx, mul_one, he] at h

theorem augmented_radius : worst (slopes ∪ vertical) (π / 8) := by
  apply worst_of_bounds
  · intro x hx
    by_cases h : x ∈ slopes
    · refine ⟨x, Or.inl h, hx, ?_⟩
      rw [self_direction hx]
      positivity
    by_cases hv : angle x (pole x) ≤ π / 8
    · exact ⟨pole x, Or.inr rfl, pole_unit x, hv⟩
    · refine ⟨diag x, Or.inl (diag_mem x), diag_unit x, ?_⟩
      rw [split_angle hx h]
      linarith
  · obtain ⟨x, hx, hi, hv⟩ := bisector
    refine ⟨x, hx, ?_⟩
    intro y h hy
    rcases h with h | h
    · have hb := vertical_lower hy h (show Complex.I ∈ vertical from rfl) Complex.norm_I
      have ht := angle_le_angle_add_angle y x Complex.I
      rw [angle_comm y x, hi] at ht
      linarith
    · exact hv y h hy

#print axioms slope_radius
#print axioms augmented_radius
end
end JetWords.Planar
