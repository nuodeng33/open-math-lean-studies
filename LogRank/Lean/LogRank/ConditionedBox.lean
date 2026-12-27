module

public import LogRank.SignalCondition

/-! Compute the mass on a rectangle by conditioning each side.
Both prior densities are relative to the same uniform labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {p : X → ℝ} {q : Y → ℝ} {A : Finset X} {B : Finset Y}

theorem raw_box (p : X → ℝ) (q : Y → ℝ) (A : Finset X) (B : Finset Y) :
    box (pair p q) A B = area X Y * (weight p A * weight q B) := by
  simp only [box,pair,← mul_sum,← sum_mul,area,weight]
  field_simp

theorem conditioned_box (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (ha : A.Nonempty) (hb : B.Nonempty) (Z : X → Y → ℝ) :
    box (pair p q * Z) A B = area X Y * (weight p A * weight q B) *
      expectation Z (onSet p A) (onSet q B) := by
  classical
  have ht : 0 < area X Y := area_pos _ _
  have hx := weight_pos hp ha
  have hy := weight_pos hq hb
  have hr (x : X) (y : Y) :
      weight p A * weight q B * (onSet p A x * onSet q B y * Z x y) =
      if x ∈ A then (if y ∈ B then p x*q y*Z x y else 0) else 0 := by
    unfold onSet
    by_cases hi : x ∈ A
    · by_cases hj : y ∈ B
      · simp only [hi,hj,ite_true]; field_simp
      simp [hi,hj]
    simp [hi]
  rw [expectation,mul_assoc,← mul_div_assoc,mul_div_cancel₀ _ ht.ne']
  simp only [mass,box,pair,Pi.mul_apply,mul_sum,hr]
  simp only [← ite_sum_zero,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem log_mass {r d : ℝ} (hr : 0 < r) (hd : 1 ≤ d) :
    r*(-Real.log r-Real.log d) ≤ 1/d := by
  have hp : 0 < d := by linarith
  have he : -Real.log r-Real.log d = Real.log (1/(r*d)) := by
    rw [Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_mul hr.ne' hp.ne']
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (by positivity : 0 < 1/(r*d))).trans
      (sub_le_self _ zero_le_one)) hr.le).trans_eq
  field_simp

end LogRank.Signal
