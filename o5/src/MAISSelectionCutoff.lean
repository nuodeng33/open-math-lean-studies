module

public import MAISSelectionSupport
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

/-!
# O5(c): a width-one spectral cutoff

Schur orthogonality supplies the two orthonormal matrix-coefficient families in
the application. The group-specific weight action and conjugacy-class sizes
are inputs.
-/

open Finset ComplexConjugate
open scoped BigOperators

namespace MAIS.SelectionCutoff

noncomputable section

open SelectionSupport (classWeight)

section Pairing

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Pairing of rank-one factors with a character expansion having all singular
values `1 / d`, indexed by the `d²` matrix coefficients. -/
def rankOnePairing (d : ℕ) (left : Fin d × Fin d → E) (right : Fin d × Fin d → F)
    (u : E) (v : F) : ℂ :=
  (∑ j, inner ℂ (left j) u * conj (inner ℂ (right j) v)) / (d : ℂ)

/-- Bessel's inequality on both sides gives the width-one character bound. -/
theorem rankOnePairing_bound (d : ℕ) (left : Fin d × Fin d → E) (right : Fin d × Fin d → F)
    (hleft : Orthonormal ℂ left) (hright : Orthonormal ℂ right) (u : E) (v : F) :
    ‖rankOnePairing d left right u v‖ ≤ ‖u‖ * ‖v‖ / (d : ℝ) := by
  let f (j : Fin d × Fin d) := ‖inner ℂ (left j) u‖
  let g (j : Fin d × Fin d) := ‖inner ℂ (right j) v‖
  have hleft' : (∑ j, f j ^ 2) ≤ ‖u‖ ^ 2 := hleft.sum_inner_products_le u
  have hright' : (∑ j, g j ^ 2) ≤ ‖v‖ ^ 2 := hright.sum_inner_products_le v
  have hsum : (∑ j, f j * g j) ≤ ‖u‖ * ‖v‖ := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity : 0 ≤ ‖u‖ * ‖v‖)
    simp only [← pow_two, mul_pow]
    exact (Finset.sum_mul_sq_le_sq_mul_sq univ f g).trans
      (mul_le_mul hleft' hright' (by positivity) (sq_nonneg _))
  have htri : ‖∑ j, inner ℂ (left j) u * conj (inner ℂ (right j) v)‖ ≤ ∑ j, f j * g j := by
    simpa only [f, g, norm_mul, Complex.norm_conj] using
      (norm_sum_le univ (fun j => inner ℂ (left j) u * conj (inner ℂ (right j) v)))
  rw [rankOnePairing, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (htri.trans hsum) (Nat.cast_nonneg _)

end Pairing

/-- If a transitive orbit contains one occurring weight and occurrence is
preserved by transport, independent occurring weight vectors bound the degree. -/
theorem degree_ge_of_transitive_weights {H ι E : Type*} [Monoid H] [Fintype ι]
    [MulAction H ι] [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (occurs : ι → Prop) (witness : ∃ i, occurs i)
    (htrans : ∀ i j : ι, ∃ a : H, a • i = j)
    (htransport : ∀ (a : H) (i : ι), occurs i → occurs (a • i))
    (weightVector : {i // occurs i} → E) (hlinear : LinearIndependent ℂ weightVector) :
    Fintype.card ι ≤ Module.finrank ℂ E := by
  obtain ⟨i, hi⟩ := witness
  have hall (j : ι) : occurs j := by
    obtain ⟨a, rfl⟩ := htrans i j
    exact htransport a i hi
  let embed (j : ι) : {j // occurs j} := ⟨j, hall j⟩
  have hinjective : Function.Injective embed := fun _ _ h => congrArg Subtype.val h
  exact (hlinear.comp embed hinjective).fintype_card_le_finrank

/-- Group pairs of conjugate characters by the same weight definition used elsewhere in O5. -/
theorem classWeight_bound {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (classOf : ι → κ) (pairing : ι → ℂ) (dimension : ι → ℕ)
    (scale : ℝ) (hscale : 0 ≤ scale) (d : ℕ) (hd : 0 < d) (k : κ)
    (hdegree : ∀ i, d ≤ dimension i)
    (hclass : (univ.filter (fun i => classOf i = k)).card ≤ 2)
    (hpairing : ∀ i, ‖pairing i‖ ≤ scale / (dimension i : ℝ)) :
    classWeight classOf pairing scale k ≤ Real.sqrt 2 / (d : ℝ) := by
  by_cases hzero : scale = 0
  · simp [classWeight, hzero]
    positivity
  have hs : 0 < scale := lt_of_le_of_ne hscale (Ne.symm hzero)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hnormalized (i : ι) : ‖pairing i‖ / scale ≤ 1 / (d : ℝ) := by
    apply (div_le_iff₀ hs).2
    rw [one_div, inv_mul_eq_div]
    exact (hpairing i).trans (div_le_div_of_nonneg_left hscale hd' (by exact_mod_cast hdegree i))
  have hsq (i : ι) : (‖pairing i‖ / scale) ^ 2 ≤ (1 / (d : ℝ)) ^ 2 := by
    exact pow_le_pow_left₀ (div_nonneg (norm_nonneg (pairing i)) hscale) (hnormalized i) 2
  have hcard : ((univ.filter (fun i => classOf i = k)).card : ℝ) ≤ 2 := by exact_mod_cast hclass
  have hsum : (∑ i ∈ univ.filter (fun i => classOf i = k), (‖pairing i‖ / scale) ^ 2) ≤
      2 / (d : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _i ∈ univ.filter (fun i => classOf i = k), (1 / (d : ℝ)) ^ 2 :=
        sum_le_sum fun i _ => hsq i
      _ = ((univ.filter (fun i => classOf i = k)).card : ℝ) * (1 / (d : ℝ)) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * (1 / (d : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = _ := by rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
  unfold classWeight
  calc
    _ ≤ Real.sqrt (2 / (d : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = _ := by rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hd'.le]

/-- The cutoff arithmetic is strict, so equality at the threshold causes no ambiguity. -/
theorem sqrt_two_div_511_lt : Real.sqrt 2 / 511 < 1 / 200 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₀ := Real.sqrt_nonneg 2
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 511)).2
  by_contra! h
  have hsq : ((1 / 200 : ℝ) * 511) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by gcongr
  rw [hs] at hsq
  norm_num at hsq

/-- Any state satisfying the degree-dependent width-one bound has the empty key
set at the example cutoff, including a zero centered logit tensor. -/
theorem empty_keySet_of_pairing_bound {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (classOf : ι → κ) (pairing : ι → ℂ) (dimension : ι → ℕ) (scale : ℝ)
    (hscale : 0 ≤ scale) (hdegree : ∀ i, 511 ≤ dimension i)
    (hclasses : ∀ k, (univ.filter (fun i => classOf i = k)).card ≤ 2)
    (hpairing : ∀ i, ‖pairing i‖ ≤ scale / (dimension i : ℝ)) :
    {k | (1 / 200 : ℝ) ≤ classWeight classOf pairing scale k} = ∅ := by
  ext k
  have h := classWeight_bound classOf pairing dimension scale hscale 511 (by decide) k
    hdegree (hclasses k) hpairing
  exact iff_false_intro (not_le_of_gt (h.trans_lt sqrt_two_div_511_lt))

/-- The O5(c) threshold detector for any width-one state at the stated class sizes
and degrees. Applied pointwise, the conclusion is independent of time and dynamics. -/
theorem widthOne_empty_keySet {ι κ E F : Type*} [Fintype ι] [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (classOf : ι → κ) (dimension : ι → ℕ)
    (left : ∀ i, Fin (dimension i) × Fin (dimension i) → E)
    (right : ∀ i, Fin (dimension i) × Fin (dimension i) → F)
    (hleft : ∀ i, Orthonormal ℂ (left i)) (hright : ∀ i, Orthonormal ℂ (right i))
    (hdegree : ∀ i, 511 ≤ dimension i)
    (hclasses : ∀ k, (univ.filter (fun i => classOf i = k)).card ≤ 2) (u : E) (v : F) :
    {k | (1 / 200 : ℝ) ≤ classWeight classOf
      (fun i => rankOnePairing (dimension i) (left i) (right i) u v) (‖u‖ * ‖v‖) k} = ∅ :=
  empty_keySet_of_pairing_bound classOf _ dimension _ (by positivity) hdegree hclasses
    (fun i => rankOnePairing_bound (dimension i) (left i) (right i) (hleft i) (hright i) u v)

#print axioms rankOnePairing_bound
#print axioms degree_ge_of_transitive_weights
#print axioms classWeight_bound
#print axioms sqrt_two_div_511_lt
#print axioms empty_keySet_of_pairing_bound
#print axioms widthOne_empty_keySet

end

end MAIS.SelectionCutoff
