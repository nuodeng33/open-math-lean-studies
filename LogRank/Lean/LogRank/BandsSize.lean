module

public import LogRank.BandsWitness

/-! A common starting index keeps the moment in the unit ball. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


theorem cell_le (x y z : V) (u : Key V 3 → ℝ) :
    cell x y z ⬝ᵥ u ≤ Real.sqrt (en u) := by
  have h : (u (three x y z))^2 ≤ en u := by
    rw [en_sum]
    exact single_le_sum (f := fun i => u i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  simp only [cell,dotProduct,Pi.single_apply,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true]
  exact (le_abs_self _).trans (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h)

theorem triple_le (x y z : V) (u : Key V 3 → ℝ) :
    triple x y z ⬝ᵥ u ≤ 6 * Real.sqrt (en u) := by
  simp only [triple,add_dotProduct]
  linarith only [cell_le x y z u,cell_le x z y u,cell_le y x z u,
    cell_le y z x u,cell_le z x y u,cell_le z y x u]

theorem witness_le (i : ℕ) (l : A → ℕ) (u : W A → ℝ) :
    witness i l ⬝ᵥ u ≤ Fintype.card A * (12 * scale i * Real.sqrt (en u)) := by
  rw [witness,sum_dotProduct,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun a _ => ?_
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (triple_le (left a) (right a) (mark a) u)
    (scale_pos i).le
  have k := mul_le_mul_of_nonneg_left (triple_le (small a) none (mark a) u)
    (scale_pos (i+l a)).le
  have v := mul_le_mul_of_nonneg_right (scale_le i (l a)) (Real.sqrt_nonneg (en u))
  linarith only [h,k,v]

theorem witness_small (l : A → ℕ) : en (witness (Fintype.card A) l) ≤ 1 := by
  let m := Fintype.card A
  let w := witness m l
  have hw : en w ≤ Real.sqrt (en w) := by
    apply (witness_le m l w).trans
    change (m:ℝ) * _ ≤ _
    have ha := (div_le_one (amp_pos m)).2 (fits m)
    rw [div_eq_mul_inv] at ha
    rw [scale,← mul_assoc]
    apply mul_le_of_le_one_left (Real.sqrt_nonneg _)
    linarith only [ha]
  have hu := Real.sqrt_nonneg (en w)
  change en w ≤ 1
  nlinarith only [hw,hu,Real.sq_sqrt (en_nn w)]

end LogRank.Bands
