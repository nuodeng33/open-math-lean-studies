import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ReflectionTenth

variable {K : Type*} [Field K]

def J (d x h w : K) : K := (-3*d - 3*x/2 + 5/2)*h + 5*w/2

def S (d x f h w z : K) : K :=
  (-3*d^2 - 3*d*x + 5*d - x^2/2 + 5*x/2 + 3/10)*h + 2*f*z/3 +
    (5*d + 5*x/2 - 1/2)*w

/-- Eliminating w leaves a strictly positive quadratic coefficient of h. -/
theorem ordered_vanishing [LinearOrder K] [IsStrictOrderedRing K] {d x f h w z : K}
    (hs : S d x f h w z = 0) (hz : z = 0) (hj : J d x h w = 0) :
    h = 0 ∧ w = 0 := by
  unfold J at hj
  unfold S at hs
  have hp : 0 < 30*(d + x/2 - 1/10)^2 + 5*x^2/2 + 77/10 := by
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)))
      (div_pos (by norm_num) (by norm_num))
  have he : (30*(d + x/2 - 1/10)^2 + 5*x^2/2 + 77/10)*h = 0 := by
    linear_combination 10*hs - (20*d + 10*x - 2)*hj - (20*f/3)*hz
  have hh := (mul_eq_zero.mp he).resolve_left hp.ne'
  refine ⟨hh, ?_⟩
  rw [hh, mul_zero, zero_add] at hj
  linear_combination 2*hj/5

/-- The first two constraints force l and x to be nonzero. No order is needed. -/
theorem field_vanishing [CharZero K] {d x f h w z l : K}
    (ef : -8 = 2*l*f) (ex : f*(x*l-1) = 0) (eh : x*h = 0)
    (ez : -h/5 = 2*l*z) (ej : h = 2*l*J d x h w) :
    h = 0 ∧ w = 0 ∧ z = 0 := by
  have hn : 2*l*f ≠ 0 := by rw [← ef]; norm_num
  have hl : 2*l ≠ 0 := left_ne_zero_of_mul hn
  have hf : f ≠ 0 := right_ne_zero_of_mul hn
  have hxl := sub_eq_zero.mp ((mul_eq_zero.mp ex).resolve_left hf)
  have hx : x ≠ 0 := left_ne_zero_of_mul (show x*l ≠ 0 by rw [hxl]; exact one_ne_zero)
  have hh := (mul_eq_zero.mp eh).resolve_left hx
  subst h
  have hj := (mul_eq_zero.mp ej.symm).resolve_left hl
  simp only [J, mul_zero, zero_add] at hj
  refine ⟨rfl, ?_, ?_⟩
  · linear_combination 2*hj/5
  · exact (mul_eq_zero.mp (show 2*l*z = 0 by simpa using ez.symm)).resolve_left hl

#print axioms ordered_vanishing
#print axioms field_vanishing

end MF25.ReflectionTenth
