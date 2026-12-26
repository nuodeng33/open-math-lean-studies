module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An inequality for all two-dimensional real frames.
We use the three real coordinates w = a² + b², x = a² - b² and y = 2ab.
The relation w² = x² + y² is essential here.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Finset

private theorem close_moments (N S X Y Z p t : ℝ) (hn : 0 < N) (hs : 4 ≤ N*S)
    (ht : N*p ≤ (N*S-4)*t) (he : t^2+(S-t)^2 ≤ X^2+Y^2+2*Z^2) :
    6*S ≤ N*(S^2+X^2+Y^2+2*Z^2-2*p) := by
  have hu : 0 ≤ N*(N*(S-t)^2+4*t-3*S) := by
    linarith only [sq_nonneg (N*(S-t)-2),hs]
  have hh := nonneg_of_mul_nonneg_right hu hn
  linarith only [hh,ht,mul_le_mul_of_nonneg_left he hn.le]

theorem moment_bound (N S X Y Z q r : ℝ) (hn : 0 < N) (hs : 4 ≤ N*S)
    (hxy : S = X + Y)
    (hcs : N*(q^2+r^2)^2 ≤ (N*S-4)*(X*q^2+2*Z*q*r+Y*r^2)) :
    6*S ≤ N*(S^2+X^2+Y^2+2*Z^2-2*(q^2+r^2)) := by
  subst S
  by_cases h : q^2+r^2 = 0
  · refine close_moments _ _ _ _ _ _ ((X+Y)/2) hn hs ?_ ?_
    · rw [h,mul_zero]
      have hp := nonneg_of_mul_nonneg_right (le_trans (by norm_num) hs) hn
      exact mul_nonneg (sub_nonneg.mpr hs) (by positivity)
    · linarith only [sq_nonneg (X-Y),sq_nonneg Z]
  have hp : 0 < q^2+r^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  refine close_moments _ _ _ _ _ _ ((X*q^2+2*Z*q*r+Y*r^2)/(q^2+r^2)) hn hs ?_ ?_
  · rw [← mul_div_assoc,le_div_iff₀ hp, mul_assoc,← pow_two]
    exact hcs
  · field_simp
    linarith only [sq_nonneg ((X-Y)*q*r - Z*(q^2-r^2))]

variable {ι : Type*}

private theorem centered (s : Finset ι) (w x y : ι → ℝ)
    (hw : ∑ i ∈ s, w i = 2) (hx : ∑ i ∈ s, x i = 0) (hy : ∑ i ∈ s, y i = 0)
    (N : ℝ) (hn : N = s.card) (hp : 0 < N)
    (q r : ℝ) (hq : q = ∑ i ∈ s, w i * x i) (hr : r = ∑ i ∈ s, w i * y i) :
    N*(q^2+r^2)^2 ≤ (N*(∑ i ∈ s, w i^2)-4) *
      ((∑ i ∈ s, x i^2)*q^2+2*(∑ i ∈ s, x i*y i)*q*r+(∑ i ∈ s, y i^2)*r^2) := by
  have e₁ : ∑ i ∈ s, (N*w i-2) * (q*x i+r*y i) = N*(q^2+r^2) := by
    calc
      _ = ∑ i ∈ s, (N*q*(w i*x i)+N*r*(w i*y i)-(2*q*x i+2*r*y i)) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
          ← mul_sum,← mul_sum,← hq,← hr,hx,hy]
        ring
  have e₂ : ∑ i ∈ s, (N*w i-2)^2 = N*(N*(∑ i ∈ s, w i^2)-4) := by
    calc
      _ = ∑ i ∈ s, (N^2*w i^2-4*N*w i+4) := sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hw,sum_const,nsmul_eq_mul,← hn]
        ring
  have e₃ : ∑ i ∈ s, (q*x i+r*y i)^2 =
      (∑ i ∈ s, x i^2)*q^2+2*(∑ i ∈ s, x i*y i)*q*r+(∑ i ∈ s, y i^2)*r^2 := by
    calc
      _ = ∑ i ∈ s, (q^2*x i^2+(2*q*r)*(x i*y i)+r^2*y i^2) := sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
        ring
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => N*w i-2) (fun i => q*x i+r*y i)
  rw [e₁,e₂,e₃] at h
  apply le_of_mul_le_mul_left _ hp
  linarith only [h]

theorem area_fourth (s : Finset ι) (a b : ι → ℝ) (ha : ∑ i ∈ s, a i ^ 2 = 1)
    (hb : ∑ i ∈ s, b i ^ 2 = 1) (hab : ∑ i ∈ s, a i * b i = 0) :
    3 * (∑ i ∈ s, (a i ^ 2 + b i ^ 2)^2) ≤
      2 * (s.card : ℝ) * ∑ i ∈ s, ∑ j ∈ s, (a i*b j-a j*b i)^4 := by
  let w (i : ι) := a i^2 + b i^2
  let x (i : ι) := a i^2 - b i^2
  let y (i : ι) := 2 * (a i * b i)
  have hw : ∑ i ∈ s, w i = 2 := by
    simp only [w,sum_add_distrib,ha,hb]
    norm_num
  have hx : ∑ i ∈ s, x i = 0 := by simp [x,sum_sub_distrib,ha,hb]
  have hy : ∑ i ∈ s, y i = 0 := by simp [y,← mul_sum,hab]
  have he : ∑ i ∈ s, w i^2 = (∑ i ∈ s, x i^2) + ∑ i ∈ s, y i^2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by dsimp [w,x,y]; ring
  have hp : 0 < (s.card : ℝ) := by
    have hn : s.Nonempty := nonempty_of_ne_empty (by intro h; simp [h] at ha)
    exact Nat.cast_pos.mpr (card_pos.mpr hn)
  have hc : 4 ≤ (s.card : ℝ) * (∑ i ∈ s, w i^2) := by
    have hc' := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) w
    simp only [one_mul,hw,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc'
    norm_num at hc'
    exact hc'
  have hv := moment_bound _ _ _ _ _ _ _ hp hc he
    (centered s w x y hw hx hy _ rfl hp _ _ rfl rfl)
  have hi : 4*(∑ i ∈ s, ∑ j ∈ s, (a i*b j-a j*b i)^4) =
      (∑ i ∈ s, w i^2)^2 + (∑ i ∈ s, x i^2)^2 + (∑ i ∈ s, y i^2)^2 +
      2*(∑ i ∈ s, x i*y i)^2 - 2*((∑ i ∈ s, w i*x i)^2+(∑ i ∈ s, w i*y i)^2) := by
    simp only [pow_two,sum_mul_sum]
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp [w,x,y]
    ring
  rw [← hi] at hv
  change 3*(∑ i ∈ s, w i^2) ≤ _
  linarith only [hv]

end TR03
