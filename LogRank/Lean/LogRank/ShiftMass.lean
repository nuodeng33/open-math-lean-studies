module

public import LogRank.ShiftAverage

/-! A greedy doubling step for a centered vector-valued function. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


variable {T : I → Y → Y} [Nonempty Y] [Nonempty I]
variable {J : Type} [Fintype J]

def mass (w : Y → J → ℝ) := ∑ y, w y ⬝ᵥ w y

def doubleAt (t : Y → Y) (w : Y → J → ℝ) (y : Y) := w y + w (t y)

omit [Nonempty Y] [Nonempty I] [Fintype J] in
theorem double_center {t : Y → Y} (ht : Function.Bijective t)
    {w : Y → J → ℝ} (hc : ∑ y, w y = 0) : ∑ y, doubleAt t w y = 0 := by
  have he : (∑ y, w (t y)) = ∑ y, w y := Equiv.sum_comp (Equiv.ofBijective _ ht) w
  rw [show doubleAt t w = fun y => w y + w (t y) from rfl,sum_add_distrib,he,hc,add_zero]

omit [Nonempty I] in
theorem cross_zero (ht : Uniform T) {w : Y → J → ℝ} (hc : ∑ y, w y = 0) :
    (∑ i, ∑ y, w y ⬝ᵥ w (T i y)) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun y _ => ?_
  have hs := ht y (fun z => w y ⬝ᵥ w z)
  have hh : ∑ z, w y ⬝ᵥ w z = 0 := by rw [← dotProduct_sum,hc,dotProduct_zero]
  rw [hh,mul_zero] at hs
  exact (mul_eq_zero.mp hs).resolve_left (by positivity)

omit [Nonempty I] in
theorem double_mass (ht : Uniform T) {w : Y → J → ℝ} (hc : ∑ y, w y = 0) :
    (∑ i, mass (doubleAt (T i) w)) = (Fintype.card I:ℝ) * (2 * mass w) := by
  have he (i : I) (y : Y) :
      doubleAt (T i) w y ⬝ᵥ doubleAt (T i) w y =
        w y ⬝ᵥ w y + w (T i y) ⬝ᵥ w (T i y) + 2 * (w y ⬝ᵥ w (T i y)) := by
    simp only [doubleAt,add_dotProduct,dotProduct_add,dotProduct_comm (w (T i y)) (w y)]
    ring
  have ha := average ht (fun y => w y ⬝ᵥ w y)
  simp only [mass,he,sum_add_distrib,← Finset.mul_sum,ha,cross_zero ht hc,sum_const,
    card_univ,nsmul_eq_mul]
  ring

theorem double_pick (ht : Uniform T) {w : Y → J → ℝ} (hc : ∑ y, w y = 0) :
    ∃ i, mass (doubleAt (T i) w) ≤ 2 * mass w := by
  by_contra! h
  have hs := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i)
  rw [sum_const,card_univ,nsmul_eq_mul,double_mass ht hc] at hs
  exact lt_irrefl _ hs

end LogRank.Translates
