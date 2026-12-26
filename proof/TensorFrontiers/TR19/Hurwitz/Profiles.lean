module

public import TensorFrontiers.TR19.Hurwitz.Isometry
public import TensorFrontiers.TR19.Quaternion.Blocks

/-!
# Extracting normed multiplications from full blocks

A family with unit operator bound and every slice at maximal Frobenius
norm is an orthogonal multiplication. Apply the trace argument first to
each slice and then to the maps obtained by fixing one row.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Hurwitz

open Pencil Square
open scoped Matrix

variable {k q : ℕ}

private theorem row_saturation {M : Matrix (Fin k) (Fin q) ℝ} (h : Bound M 1)
    (hs : matSq M = k) (i : Fin k) : vecSq (M i) = 1 := by
  have hle (j : Fin k) : vecSq (M j) ≤ 1 := by
    have hj := h (Pi.single j 1)
    rw [Matrix.single_one_vecMul, sq_single, mul_one] at hj
    exact hj
  have heq : ∑ j, vecSq (M j) = ∑ _ : Fin k, (1 : ℝ) := hs.trans (by simp)
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp heq i (Finset.mem_univ _)

private theorem bound_all {A : Family k q} (h : Controls A 1) (x : Fin k → ℝ) :
    Bound (combine A x) (vecSq x) := by
  by_cases hx : x = 0
  · simp [Bound, hx, combine, vecSq]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hx' : 0 < vecSq x :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  let r := Real.sqrt (vecSq x)
  have hr : 0 < r := Real.sqrt_pos.mpr hx'
  have hr2 : r ^ 2 = vecSq x := Real.sq_sqrt hx'.le
  let u := r⁻¹ • x
  have hu : vecSq u = 1 := by
    rw [show u = r⁻¹ • x from rfl, vecSq_smul, inv_pow, hr2, inv_mul_cancel₀ hx'.ne']
  have he : x = r • u := by
    unfold u
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  intro y
  have hl := h u hu y
  rw [one_mul] at hl
  conv_lhs => rw [he, combine_smul, Matrix.vecMul_smul, vecSq_smul, hr2]
  exact mul_le_mul_of_nonneg_left hl hx'.le

private def rowMap (A : Family k q) (j : Fin q) : Matrix (Fin k) (Fin q) ℝ :=
  Matrix.of fun i l => A i j l

private theorem rowMap_mul (A : Family k q) (j : Fin q) (x : Fin k → ℝ) :
    x ᵥ* rowMap A j = combine A x j := by
  ext l
  simp [combine, rowMap, Matrix.vecMul, dotProduct, Matrix.sum_apply]

theorem of_profile (h : Profile k q q 0) : OrthMul k q := by
  obtain ⟨A,hA,hsq⟩ := h
  have hs (i : Fin k) : matSq (A i) = q := by simpa using hsq i
  have hb (i : Fin k) : Bound (A i) 1 := by
    have hi := hA _ (sq_single i)
    rwa [combine_basis] at hi
  have hrow (j : Fin q) : Bound (rowMap A j) 1 := by
    intro x
    have hj := bound_all hA x (Pi.single j 1)
    rw [Matrix.single_one_vecMul, sq_single, mul_one] at hj
    rw [rowMap_mul, one_mul]
    exact hj
  have hmat (j : Fin q) : matSq (rowMap A j) = k := by
    calc
      _ = ∑ _ : Fin k, (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ => row_saturation (hb i) (hs i) j
      _ = _ := by simp
  refine ⟨A, fun x y => norm_of_gram (gram_of_rows (bound_all hA x) ?_) y⟩
  intro j
  have he := norm_of_gram (gram_of_rows (hrow j) (row_saturation (hrow j) (hmat j))) x
  rwa [rowMap_mul, one_mul] at he

end TensorFrontiers.TR19.Hurwitz

namespace TensorFrontiers.TR19.OrthMul

open Pencil Square
open scoped Matrix

variable {k l q : ℕ}

theorem init (h : OrthMul (k + 1) q) : OrthMul k q := by
  obtain ⟨A,hA⟩ := h
  refine ⟨fun i => A i.castSucc, fun x y => ?_⟩
  let z : Fin (k + 1) → ℝ := Fin.snoc x 0
  have hz : vecSq z = vecSq x := by
    unfold vecSq
    rw [Fin.sum_univ_castSucc]
    simp [z]
  have he : combine (fun i : Fin k => A i.castSucc) x = combine A z := by
    unfold combine
    rw [Fin.sum_univ_castSucc (fun i => z i • A i)]
    simp [z]
  rw [he, hA, hz]

theorem restrict (h : OrthMul k q) (hl : l ≤ k) : OrthMul l q := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih h.init

end TensorFrontiers.TR19.OrthMul
