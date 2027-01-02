module

public import LogRank.KelvinSigns

/-! Joint fourth energy is comparable to the mean of scalar fourth energies over signs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

def total4 (d : ℕ) (X : J → FieldOf I) :=
  ∑ i, ∑ j, sqMean d (X i * X j)

def draw (X : J → FieldOf I) (e : J → Bool) :=
  ∑ j, (Positive.sign (e j):ℂ) • X j

def trials (d : ℕ) (X : J → FieldOf I) :=
  ∑ e, sqMean d (draw X e * draw X e)

theorem total4_eq (d : ℕ) (X : J → FieldOf I) :
    total4 d X = ∑ x : Nodes I d, prob x * (∑ j, Complex.normSq (X j (coord x)))^2 := by
  simp only [total4,sqMean,Pi.mul_apply,map_mul,sq,sum_mul_sum]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact sum_comm

theorem trials_eq (d : ℕ) (X : J → FieldOf I) :
    trials d X = ∑ x : Nodes I d, prob x *
      ∑ e, (Complex.normSq (combo (fun j => X j (coord x)) e))^2 := by
  rw [trials]
  simp only [sqMean,Pi.mul_apply,map_mul]
  simp only [draw,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    combo,sq]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

theorem trials_lower (d : ℕ) (X : J → FieldOf I) :
    (Fintype.card (J → Bool):ℝ) * total4 d X ≤ trials d X := by
  rw [total4_eq,trials_eq,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (combo_lower _) (prob_nn _)

theorem trials_upper (d : ℕ) (X : J → FieldOf I) :
    trials d X ≤ 3*(Fintype.card (J → Bool):ℝ) * total4 d X := by
  rw [total4_eq,trials_eq,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm (3*(_ : ℝ))]
  exact mul_le_mul_of_nonneg_left (combo_upper _) (prob_nn _)

theorem total4_le {X Y : J → FieldOf I} {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ e, sqMean d (draw X e * draw X e) ≤ a * sqMean d (draw Y e * draw Y e)) :
    total4 d X ≤ 3*a * total4 d Y := by
  have hh : trials d X ≤ a * trials d Y := by
    rw [trials,trials,mul_sum]
    exact sum_le_sum fun e _ => he e
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (Fintype.card (J → Bool):ℝ) by positivity)
  exact (((trials_lower d X).trans hh).trans (mul_le_mul_of_nonneg_left (trials_upper d Y)
    ha)).trans_eq (by ring)

end LogRank.Kelvin
