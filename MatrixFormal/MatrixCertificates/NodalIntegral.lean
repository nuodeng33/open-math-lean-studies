import MatrixCertificates.Collocation
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MatrixCertificates

open Polynomial

/-- The integration matrix in the problem statement: entry (i,k) is the
integral of the k-th Lagrange basis polynomial from zero to node i. -/
noncomputable def nodalIntegral (q : ℝ) : M4 := fun i k =>
  ∫ t in (0 : ℝ)..node q i, (Lagrange.basis Finset.univ (node q) k).eval t

private theorem interpolate_monomial {q : ℝ} (hq : 0 < q) (h1 : q < 1)
    (j : Fin 4) (t : ℝ) :
    (∑ k : Fin 4, (node q k)^j.val * (Lagrange.basis Finset.univ (node q) k).eval t)
      = t^j.val := by
  have hinj : Function.Injective (node q) := by
    intro a b h
    exact Fin.ext ((pow_right_strictAnti₀ hq h1).injective h)
  have hdeg : (X ^ j.val : ℝ[X]).degree < (Finset.univ : Finset (Fin 4)).card := by
    simp only [degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast j.isLt
  have hpoly := Lagrange.eq_interpolate (f := (X ^ j.val : ℝ[X])) hinj.injOn hdeg
  simpa [Lagrange.interpolate_apply, eval_finset_sum] using
    (congrArg (Polynomial.eval t) hpoly).symm

/-- The matrix certified by the algebraic pencil coincides with the matrix of
actual integrals over the real numbers, entry for entry. -/
theorem nodalIntegral_eq {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    nodalIntegral q = collocation q := by
  apply unique_of_moments hq h1
  ext i j
  rw [Matrix.mul_apply]
  let L (k : Fin 4) := Lagrange.basis Finset.univ (node q) k
  have hsum (t : ℝ) : (∑ k : Fin 4, (L k).eval t * derivativeValues q k j) =
      (j.val + 1 : ℝ) * t ^ j.val := by
    rw [← interpolate_monomial hq h1 j t, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (L k).eval t * (((j : ℝ) + 1) * (node q k)^j.val) = _
    dsimp [L]
    ring
  have hint (k : Fin 4) : IntervalIntegrable
      (fun t : ℝ => (L k).eval t * derivativeValues q k j)
      MeasureTheory.volume 0 (node q i) :=
    ((L k).continuous.mul continuous_const).intervalIntegrable ..
  change (∑ k : Fin 4, (∫ t in (0 : ℝ)..node q i, (L k).eval t) * derivativeValues q k j) = _
  simp_rw [← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finset_sum (fun k _ => hint k)]
  simp_rw [hsum]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
  unfold primitiveValues
  field_simp

/-- Ascending node order, q³,q²,q,1, as in the published IE-28 formulation. -/
def ascendingNode (q : ℝ) (i : Fin 4) : ℝ := node q i.rev

/-- The ascending-order matrix defined directly by its Lagrange integrals. -/
noncomputable def ascendingNodalIntegral (q : ℝ) : M4 := fun i k =>
  ∫ t in (0 : ℝ)..ascendingNode q i, (Lagrange.basis Finset.univ (ascendingNode q) k).eval t

theorem ascendingNodalIntegral_eq_reindex (q : ℝ) :
    ascendingNodalIntegral q = Matrix.reindex Fin.revPerm Fin.revPerm (nodalIntegral q) := by
  have basis (k : Fin 4) :
      Lagrange.basis Finset.univ (ascendingNode q) k =
        Lagrange.basis Finset.univ (node q) k.rev := by
    unfold Lagrange.basis
    apply Finset.prod_equiv (@Fin.revPerm 4)
    · intro i
      simp
    · intro i _
      rfl
  ext i k
  change (∫ t in (0 : ℝ)..node q i.rev, (Lagrange.basis Finset.univ (ascendingNode q) k).eval t) =
    ∫ t in (0 : ℝ)..node q i.rev, (Lagrange.basis Finset.univ (node q) k.rev).eval t
  rw [basis]

end MatrixCertificates
