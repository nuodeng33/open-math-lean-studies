module

public import MAISAlignmentFrontier
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! Lemma 1. General real two-dimensional orthogonal projections. -/
open Set MeasureTheory
namespace MAIS.AlignmentFrontier.Tied.Projection
noncomputable section

abbrev Pt := Fin 2 → ℝ
abbrev Plane := Matrix (Fin 2) (Fin 2) ℝ

def Z (s : ℝ) (P : Plane) (x : Pt) (i : Fin 2) : ℝ :=
  (1-s)/((2 : ℕ) : ℝ) + ∑ j, P i j * (x j - (1-s)/((2 : ℕ) : ℝ))

def error (s : ℝ) (P : Plane) (x : Pt) : ℝ := ∑ i, (x i - Z s P x i)^2

def clipped (s : ℝ) (P : Plane) (x : Pt) : ℝ := ∑ i, (x i - relu (Z s P x i))^2

def saved (s : ℝ) (P : Plane) (x : Pt) : ℝ :=
  ∑ i, if Z s P x i < 0 then Z s P x i ^ 2 - ((2 : ℕ) : ℝ) *x i*Z s P x i else 0

theorem entries {P : Plane} (hsym : P.transpose = P) (hid : P * P = P) :
    P 1 0 = P 0 1 ∧
    P 0 0 ^ 2 + P 0 1 ^ 2 = P 0 0 ∧
    P 1 1 ^ 2 + P 0 1 ^ 2 = P 1 1 ∧
    (P 0 0 + P 1 1 - 1)*P 0 1 = 0 := by
  have h : P 1 0 = P 0 1 := congrArg (fun A : Plane => A 0 1) hsym
  have H (i j : Fin 2) := congrArg (fun A : Plane => A i j) hid
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at H
  refine ⟨h,?_,?_,?_⟩
  · have he := H 0 0; rw [h] at he; linarith
  · have he := H 1 1; rw [h] at he; linarith
  · linarith [H 0 1]

theorem diag {P : Plane} (hsym : P.transpose = P) (hid : P * P = P) (hr : P.rank = 1) :
    P 0 0 + P 1 1 = 1 := by
  obtain ⟨h,h₀,h₁,hd⟩ := entries hsym hid
  by_contra hn
  have hm := sub_ne_zero.mpr hn
  have hz := (mul_eq_zero.mp hd).resolve_left hm
  have he : P 0 0 = P 1 1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (P 0 0 + P 1 1 - 1)*(P 0 0 - P 1 1) = 0 by linarith)).resolve_left hm)
  rcases mul_eq_zero.mp (show P 1 1 * (P 1 1 - 1) = 0 by rw [hz] at h₁; linarith) with hp|hp
  · have hh : P = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h,hz,he,hp]
    simp [hh] at hr
  · have hp' := sub_eq_zero.mp hp
    have hh : P = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h,hz,he,hp']
    rw [hh,Matrix.rank_one,Fintype.card_fin] at hr
    contradiction

theorem decompose (s : ℝ) {P : Plane} (hsym : P.transpose = P) (hid : P * P = P) (x : Pt) :
    error s P x =
      ((1-P 0 0-P 0 1) * (x 0-(1-s)/2)^2 +
       (1-P 1 1-P 0 1) * (x 1-(1-s)/2)^2) +
       (2*P 0 1) * tiltedAffineLoss s 1 (x 0) (x 1) := by
  obtain ⟨h,h₀,h₁,hd⟩ := entries hsym hid
  simp only [error,Fin.sum_univ_two,Z,h,tiltedAffineLoss,tiltedFirst,tiltedSecond]
  linear_combination (x 0-(1-s)/2)^2*h₀ + (x 1-(1-s)/2)^2*h₁ +
    (2*(x 0-(1-s)/2)*(x 1-(1-s)/2))*hd

theorem saving (s : ℝ) (P : Plane) (x : Pt) :
    saved s P x = error s P x - clipped s P x := by
  unfold saved error clipped
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : Z s P x i < 0
  · rw [if_pos h,relu,max_eq_left h.le]; ring
  · rw [if_neg h,relu,max_eq_right (le_of_not_gt h)]; ring

theorem saved_nonneg (s : ℝ) (P : Plane) {x : Pt} (hx : x ∈ Icc 0 1) :
    0 ≤ saved s P x := by
  apply Finset.sum_nonneg
  intro i _
  split
  · rename_i h
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (hx.1 i)) h.le).trans (sq_nonneg _))
  · exact le_rfl

theorem lemma1 {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (P : Plane) (hsym : P.transpose = P) (hid : P * P = P) (hr : P.rank = 1) :
    (∫ x, error s P x ∂inputLaw 2 s) = variance s ∧
    (∫ x, error s P x ∂inputLaw 2 s) - (∫ x, clipped s P x ∂inputLaw 2 s) =
      (∫ x, saved s P x ∂inputLaw 2 s) ∧ 0 ≤ (∫ x, saved s P x ∂inputLaw 2 s) := by
  have hE : Integrable (error s P) (inputLaw 2 s) :=
    input_integrable hs.le hs'.le (by unfold error Z; fun_prop)
  have hC : Integrable (clipped s P) (inputLaw 2 s) :=
    input_integrable hs.le hs'.le (by unfold clipped relu Z; fun_prop)
  refine ⟨?_,?_,integral_nonneg_of_ae ?_⟩
  · have hm (i : Fin 2) : (∫ x, (x i-(1-s)/2)^2 ∂inputLaw 2 s) = variance s := by
      rw [marginal_integral hs.le hs'.le i (f:= fun x => (x-(1-s)/2)^2) (by fun_prop),
        integral_constant_prediction hs.le hs'.le]
      ring
    have ht : (∫ x, tiltedAffineLoss s 1 (x 0) (x 1) ∂inputLaw 2 s) = variance s := by
      have hc : Continuous (Function.uncurry (tiltedAffineLoss s 1)) := by
        unfold Function.uncurry tiltedAffineLoss tiltedFirst tiltedSecond
        fun_prop
      rw [integral_pair_eval hs.le hs'.le (0:Fin 2) 1 (by decide) hc,
        integral_pair_mixture hs.le hs'.le hc,tilted_affine_expectation]
    simp_rw [decompose s hsym hid]
    rw [integral_add (input_integrable hs.le hs'.le (by fun_prop))
      (input_integrable hs.le hs'.le (by unfold tiltedAffineLoss tiltedFirst tiltedSecond; fun_prop)),
      integral_add (input_integrable hs.le hs'.le (by fun_prop))
        (input_integrable hs.le hs'.le (by fun_prop)),
      integral_const_mul,integral_const_mul,integral_const_mul,hm,hm,ht]
    linear_combination -(variance s) * diag hsym hid hr
  · rw [← integral_sub hE hC]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (saving s P x).symm)
  · filter_upwards [inputLaw_ae_unit 2 hs.le hs'.le] with x hx
    exact saved_nonneg s P hx

#print axioms lemma1

end
end MAIS.AlignmentFrontier.Tied.Projection
