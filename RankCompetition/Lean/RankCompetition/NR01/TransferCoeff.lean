module

public import RankCompetition.NR01.TransferQuadratic

/-! Homogenizing the linear part of the circle equation by a
complementary coordinate for every direction at a vertex. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Quadratic
variable {I : Type*} [Fintype I]

def side (x : ℝ) (a : I → ℝ) (c : I → I → ℝ) (i j : I) :=
  -a i * a j - 2 * x * a i * c i j

def circle (x y : ℝ) (a b : I → ℝ) (c : I → I → ℝ) (i j : I) :=
  side x a c i j + side y b c i j + (side x a c j i + side y b c j i)

omit [Fintype I] in
lemma circle_symm (x y : ℝ) (a b : I → ℝ) (c : I → I → ℝ) (i j : I) :
    circle x y a b c i j = circle x y a b c j i := by
  exact add_comm _ _

lemma form_side (x : ℝ) (a w : I → ℝ) (c : I → I → ℝ)
    (hc : ∀ i, w i ≠ 0 → ∑ j, c i j * w j = 1) :
    form (side x a c) w = x^2 - (x + ∑ i, a i * w i)^2 := by
  have he (i) : ∑ j, side x a c i j * w i * w j =
      -(∑ j, a j * w j) * (a i * w i) - 2*x*(a i*w i) := by
    by_cases hw : w i = 0
    · simp [hw]
    calc
      _ = ∑ j, (-(a j * w j) * (a i * w i) - 2*x*(a i*w i)*(c i j * w j)) := by
        apply sum_congr rfl
        intro j _
        unfold side
        ring
      _ = _ := by rw [sum_sub_distrib,← sum_mul,sum_neg_distrib,← mul_sum,hc i hw,mul_one]
  unfold form
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,← mul_sum]
  ring

lemma form_add (Q R : I → I → ℝ) (w : I → ℝ) :
    form (fun i j => Q i j + R i j) w = form Q w + form R w := by
  simp only [form,add_mul,sum_add_distrib]

lemma form_transpose (Q : I → I → ℝ) (w : I → ℝ) :
    form (fun i j => Q j i) w = form Q w := by
  unfold form
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

lemma form_circle (x y : ℝ) (a b w : I → ℝ) (c : I → I → ℝ)
    (hc : ∀ i, w i ≠ 0 → ∑ j, c i j * w j = 1) :
    form (circle x y a b c) w =
      2 * (x^2 + y^2 - (x + ∑ i, a i * w i)^2 - (y + ∑ i, b i * w i)^2) := by
  let Q := fun i j => side x a c i j + side y b c i j
  change form (fun i j => Q i j + Q j i) w = _
  rw [form_add Q (fun i j => Q j i),form_transpose Q]
  unfold Q
  rw [form_add,form_side x a w c hc,form_side y b w c hc]
  ring

end RankCompetition.NR01.Transfer.Quadratic
