import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace CubicReturn
open Finset

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def mass (a : I → J → ℝ) := ∑ i, ∑ j, a i j ^ 2

theorem mass_nn (a : I → J → ℝ) : 0 ≤ mass a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem matrixDot (a b : I → J → ℝ) :
    (∑ i, ∑ j, a i j * b i j)^2 ≤ mass a * mass b := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun t : I × J => a t.1 t.2) (fun t : I × J => b t.1 t.2)
  simpa only [mass, Fintype.sum_prod_type] using h

def edge (a b : I → J → ℝ) (s : I → J → ℝ) :=
  ∑ i, ∑ j, (s i j * a i j) * b i j

theorem smallEdge (a b : I → J → ℝ) (s : I → J → ℝ)
    (hs : ∀ i j, |s i j| ≤ 1) :
    edge a b s ^ 2 ≤ mass a * mass b := by
  have h : mass (fun i j => s i j * a i j) ≤ mass a := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sq_le_sq.mpr ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hs i j) (abs_nonneg _)).trans (by rw [one_mul])
  exact (matrixDot _ _).trans (mul_le_mul_of_nonneg_right h (mass_nn _))

def tri (a : I → J → ℝ) (b : I → K → ℝ) (c : J → K → ℝ)
    (s : I → J → K → ℝ) :=
  ∑ i, ∑ j, ∑ k, a i j * ((s i j k * b i k) * c j k)

theorem smallTri (a : I → J → ℝ) (b : I → K → ℝ) (c : J → K → ℝ)
    (s : I → J → K → ℝ) (hs : ∀ i j k, |s i j k| ≤ 1) :
    tri a b c s ^ 2 ≤ mass a * (mass b * mass c) := by
  let w := fun i j => ∑ k, (s i j k * b i k) * c j k
  have h : mass w ≤ mass b * mass c := by
    unfold mass
    rw [sum_mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    apply (sum_mul_sq_le_sq_mul_sq univ (fun k => s i j k * b i k) (c j)).trans
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
    refine sum_le_sum fun k _ => sq_le_sq.mpr ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hs i j k) (abs_nonneg _)).trans (by rw [one_mul])
  have he : tri a b c s = ∑ i, ∑ j, a i j * w i j := by
    simp only [tri, w, mul_sum]
  rw [he]
  exact (matrixDot a w).trans (mul_le_mul_of_nonneg_left h (mass_nn _))

end CubicReturn
