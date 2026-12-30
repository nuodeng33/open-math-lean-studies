module

public import LogRank.HaloCubePower
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Sum the even-moment comparison to keep the full scalar sign generating function. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Matrix Real
open scoped Classical

variable {r : ℕ} {I J : Type} [Fintype I] [Fintype J]

private theorem scalar_exp (c : Fin r → ℝ) :
    (∑ x, exp (scalarSum c x)) =
       (Fintype.card (Fin r → Bool):ℝ) * ∏ j, cosh (c j) := by
  let F (i : Fin r) (b : Bool) := exp ((if b then (-1:ℝ) else 1) * c i)
  have he (i : Fin r) : (∑ b, F i b) = 2 * cosh (c i) := by
    simp only [F, Fintype.sum_bool, cosh_eq, Bool.false_eq_true, ite_false, ite_true,
      neg_one_mul, one_mul]
    ring
  calc
    _ = ∏ i, ∑ b, F i b := by
      rw [Fintype.prod_sum]
      simp only [F, scalarSum, bitSign, Real.exp_sum]
    _ = _ := by
      simp only [he, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

private theorem scalar_cosh (c : Fin r → ℝ) :
    (∑ x, cosh (scalarSum c x)) =
       (Fintype.card (Fin r → Bool):ℝ) * ∏ j, cosh (c j) := by
  have he (x : Fin r → Bool) : -scalarSum c x = scalarSum (-c) x := by
    simp only [scalarSum, Pi.neg_apply, mul_neg, sum_neg_distrib]
  simp only [cosh_eq (scalarSum _ _), he, ← sum_div, sum_add_distrib, scalar_exp,
    Pi.neg_apply, cosh_neg]
  ring

def gain (z : (Fin r → Bool) → I → ℝ) (u : (Fin r → Bool) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (j : Fin r) : ℝ :=
  (Fintype.card (Fin r → Bool):ℝ)⁻¹ *
    ∑ x, bitSign x j * (u x ⬝ᵥ L j *ᵥ z x)

theorem gain_sum (z : (Fin r → Bool) → I → ℝ) (u : (Fin r → Bool) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (t : Fin r → ℝ) :
    (Fintype.card (Fin r → Bool):ℝ)⁻¹ *
      (∑ x, u x ⬝ᵥ matrixSum (fun j => t j • L j) x *ᵥ z x) =
         ∑ j, t j * gain z u L j := by
  simp only [matrixSum, Matrix.sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul,
    smul_eq_mul, gain]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  ring

theorem cube_cosh (z : (Fin r → Bool) → I → ℝ)
    (u : (Fin r → Bool) → J → ℝ) (L : Fin r → Matrix J I ℝ)
    (a t : Fin r → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a j * (v ⬝ᵥ v)) :
    cosh (∑ j, t j * gain z u L j) ≤
      (min (Fintype.card I) (Fintype.card J):ℝ) * ∏ j, cosh (t j * √(a j)) := by
  let n : ℝ := Fintype.card (Fin r → Bool)
  let m : ℝ := min (Fintype.card I) (Fintype.card J)
  let c (j : Fin r) := |t j| * √(a j)
  let b := ∑ j, t j * gain z u L j
  have h (d : ℕ) : n * b^(2*d) ≤ m * ∑ x, scalarSum c x ^ (2*d) := by
    dsimp only [b]
    rw [← gain_sum z u L t]
    exact cube_mean_compare z u (fun j => t j • L j) c hz hu
      (fun _ => mul_nonneg (abs_nonneg _) (sqrt_nonneg _)) (cube_scale L a t ha hl) d
  have hs : n * cosh b ≤ m * ∑ x, cosh (scalarSum c x) := by
    apply hasSum_le _ ((Real.hasSum_cosh b).mul_left n)
      ((hasSum_sum (s := univ) (fun x _ => Real.hasSum_cosh (scalarSum c x))).mul_left m)
    intro d
    rw [← sum_div, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h d) (by positivity)
  have he (j : Fin r) : cosh (c j) = cosh (t j * √(a j)) := by
    dsimp only [c]
    rw [← cosh_abs (x := t j * √(a j)), abs_mul, abs_of_nonneg (sqrt_nonneg (a j))]
  rw [scalar_cosh, mul_left_comm] at hs
  simp_rw [he] at hs
  exact (mul_le_mul_iff_right₀ (show 0 < n by unfold n; positivity)).mp hs

theorem cube_variational (z : (Fin r → Bool) → I → ℝ)
    (u : (Fin r → Bool) → J → ℝ) (L : Fin r → Matrix J I ℝ)
    (a t : Fin r → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a j * (v ⬝ᵥ v)) :
    (∑ j, (t j * gain z u L j - log (cosh (t j * √(a j))))) ≤
      log (2 * (min (Fintype.card I) (Fintype.card J):ℝ)) := by
  let b := ∑ j, t j * gain z u L j
  have h := cube_cosh z u L a t ha hz hu hl
  have he : exp b ≤ (2 * (min (Fintype.card I) (Fintype.card J):ℝ)) *
      ∏ j, cosh (t j * √(a j)) := by
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    change exp b ≤ 2 * cosh b
    rw [cosh_eq]
    linarith only [exp_pos (-b)]
  have hp := (exp_pos _).trans_le he
  have hf := Real.log_le_log (exp_pos _) he
  rw [log_exp, log_mul (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne'),
    log_prod (fun _ _ => (cosh_pos _).ne')] at hf
  rw [sum_sub_distrib, sub_le_iff_le_add]
  exact hf

end LogRank.Halo
