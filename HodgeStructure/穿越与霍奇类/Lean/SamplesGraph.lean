import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Two independent tanh neurons and a new observation

We use the actual real outputs with bias log(2)/2. Clearing the positive
denominators gives explicit equations in shifted exponential coordinates.
All infinitesimal tests below are tests of those equations. We never need
an analytic exponential on the test algebra.
-/

set_option autoImplicit false

namespace Samples
open Real

/-- Two dot products, one from each neuron. The output label is zero. -/
noncomputable def residual (s t : ℝ) :=
  Real.tanh (Real.log 2 / 2 + s) + 2 * Real.tanh (Real.log 2 / 2 + t) - 1

noncomputable def coord (s : ℝ) := Real.exp (2*s) - 1

variable {B : Type} [CommRing B]

def plusEq (x y : B) := x + 2*y + 2*x*y
def minusEq (x y : B) := x + 2*y + x*y
def join (x x' : B) := x + x' + x*x'

def Axis (x y : B) : Prop := plusEq x y = 0 ∧ minusEq x y = 0

def Pair (x y x' y' : B) : Prop := plusEq (join x x') (join y y') = 0


private lemma rexp_formula (z : ℝ) :
    Real.tanh z = (Real.exp (2*z)-1) / (Real.exp (2*z)+1) := by
  rw [Real.tanh_eq, two_mul, Real.exp_add, Real.exp_neg]
  have := Real.exp_pos z
  field_simp

theorem neuron (s : ℝ) :
    Real.tanh (Real.log 2 / 2 + s) = (1+2*coord s) / (3+2*coord s) := by
  rw [rexp_formula, show 2*(Real.log 2 / 2+s) = Real.log 2+2*s by ring,
      Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)]
  unfold coord
  congr 1 <;> ring

theorem neuron_opp (s : ℝ) :
    Real.tanh (Real.log 2 / 2 + -s) = (1-coord s) / (3+coord s) := by
  rw [rexp_formula, show 2*(Real.log 2 / 2+ -s) = Real.log 2+ -(2*s) by ring,
      Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_neg]
  have := Real.exp_pos (2*s)
  unfold coord
  rw [show 3+(Real.exp (2*s)-1) = 2+Real.exp (2*s) by ring]
  field_simp
  ring

theorem coord_add (s t : ℝ) : coord (s+t) = join (coord s) (coord t) := by
  unfold coord join
  rw [mul_add, Real.exp_add]
  ring

private lemma lbound (s : ℝ) : -1 < coord s := by
  unfold coord
  linarith [Real.exp_pos (2*s)]

theorem plus_test (s t : ℝ) :
    residual s t = 0 ↔ plusEq (coord s) (coord t) = 0 := by
  have h1 : 0 < 3+2*coord s := by linarith [lbound s]
  have h2 : 0 < 3+2*coord t := by linarith [lbound t]
  have h : residual s t * ((3+2*coord s)*(3+2*coord t)) =
      4 * plusEq (coord s) (coord t) := by
    rw [residual, neuron, neuron]
    unfold plusEq
    field_simp
    ring
  rw [← mul_eq_zero_iff_right (mul_pos h1 h2).ne', h,
      mul_eq_zero_iff_left (by norm_num : (4:ℝ) ≠ 0)]

theorem minus_test (s t : ℝ) :
    residual (-s) (-t) = 0 ↔ minusEq (coord s) (coord t) = 0 := by
  have h1 : 0 < 3+coord s := by linarith [lbound s]
  have h2 : 0 < 3+coord t := by linarith [lbound t]
  have h : residual (-s) (-t) * ((3+coord s)*(3+coord t)) =
      -4 * minusEq (coord s) (coord t) := by
    rw [residual, neuron_opp, neuron_opp]
    unfold minusEq
    field_simp
    ring
  rw [← mul_eq_zero_iff_right (mul_pos h1 h2).ne', h,
      mul_eq_zero_iff_left (by norm_num : (-4:ℝ) ≠ 0)]

theorem axis_iff (h2 : IsUnit (2:B)) (x y : B) :
    Axis x y ↔ x = -2*y ∧ y*y = 0 := by
  unfold Axis plusEq minusEq
  constructor
  · rintro ⟨ha,hb⟩
    have hx : x = -2*y := by linear_combination 2*hb-ha
    refine ⟨hx, h2.mul_right_eq_zero.mp ?_⟩
    rw [hx] at hb
    linear_combination -hb
  · rintro ⟨rfl,h⟩
    constructor
    · linear_combination -4*h
    · linear_combination -2*h

theorem real_axis (s t : ℝ) :
    residual s t = 0 ∧ residual (-s) (-t) = 0 ↔ s = 0 ∧ t = 0 := by
  rw [plus_test, minus_test]
  change Axis (coord s) (coord t) ↔ _
  have cz (z : ℝ) : coord z = 0 ↔ z = 0 := by
    rw [coord, sub_eq_zero, Real.exp_eq_one_iff, mul_eq_zero_iff_left (by norm_num : (2:ℝ) ≠ 0)]
  rw [axis_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0))]
  constructor
  · rintro ⟨h1,h2⟩
    have ht : coord t = 0 := (mul_eq_zero.mp h2).elim id id
    exact ⟨(cz s).mp (by rw [h1,ht,mul_zero]),(cz t).mp ht⟩
  · rintro ⟨rfl,rfl⟩
    rw [(cz 0).mpr rfl]
    simp

theorem pair_sample (s t a b : ℝ) :
    residual (s+a) (t+b) = 0 ↔ Pair (coord s) (coord t) (coord a) (coord b) := by
  rw [plus_test,coord_add,coord_add]
  rfl

theorem pair_iff (h2 : IsUnit (2:B)) {x y u v : B}
    (h : Axis x y) (g : Axis u v) :
    Pair x y u v ↔ y*v = 0 := by
  obtain ⟨rfl,hy⟩ := (axis_iff h2 x y).mp h
  obtain ⟨rfl,hv⟩ := (axis_iff h2 u v).mp g
  have e : plusEq (join (-2*y) (-2*v)) (join y v) = -(2*(y*v)) := by
    unfold plusEq join
    linear_combination (-4+4*v+8*v^2)*hy + (-4+4*y)*hv
  rw [Pair,e,neg_eq_zero,h2.mul_right_eq_zero]

theorem graph_test {ι : Type} (h2 : IsUnit (2:B))
    (G : ι → ι → Prop) (x y : ι → B) :
    ((∀ i, Axis (x i) (y i)) ∧
     (∀ i j, G i j → Pair (x i) (y i) (x j) (y j))) ↔
    ((∀ i, x i = -2*y i ∧ y i * y i = 0) ∧
     (∀ i j, G i j → y i * y j = 0)) := by
  constructor
  · rintro ⟨h,g⟩
    exact ⟨fun i => (axis_iff h2 _ _).mp (h i),
        fun i j hij => (pair_iff h2 (h i) (h j)).mp (g i j hij)⟩
  · rintro ⟨h,g⟩
    have hs := fun i => (axis_iff h2 _ _).mpr (h i)
    exact ⟨hs, fun i j hij => (pair_iff h2 (hs i) (hs j)).mpr (g i j hij)⟩

end Samples
