import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# The tied simplex encoder at the first O4 packing cap

Subtract the mean coordinate vector from each standard basis vector, then
express the resulting frame in an orthonormal basis of its hyperplane.
-/

open scoped BigOperators RealInnerProductSpace

namespace MAIS.O4SimplexEncoder

private theorem inner_eq_sum {I : Type*} [Fintype I] (x y : EuclideanSpace ℝ I) :
    inner ℝ x y = ∑ r : I, x r * y r := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

set_option maxHeartbeats 500000 in
theorem exists_simplex_encoder (n : ℕ) :
    ∃ W : Matrix (Fin n) (Fin (n + 1)) ℝ, ∀ i j,
      (W.transpose * W) i j = (if i = j then 1 else 0) - 1 / ((n : ℝ) + 1) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let u : E := WithLp.toLp 2 (fun _ => 1)
  let K : Submodule ℝ E := (ℝ ∙ u)ᗮ
  let D : ℝ := (n : ℝ) + 1
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hu : u ≠ 0 := by
    intro h
    have h0 := congrArg (fun e : E => e (0 : Fin (n + 1))) h
    simp [u, E] at h0
  have hdim : Module.finrank ℝ K = n := by
    have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu] at h
    change 1 + Module.finrank ℝ K = Module.finrank ℝ E at h
    have hE : Module.finrank ℝ E = n + 1 := finrank_euclideanSpace_fin
    omega
  let raw := fun i : Fin (n + 1) => EuclideanSpace.single i (1 : ℝ) - (1 / D) • u
  have huu : inner ℝ u u = D := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u, E, D, dotProduct]
  have ho (i : Fin (n + 1)) : inner ℝ u (raw i) = 0 := by
    change inner ℝ u (EuclideanSpace.single i (1 : ℝ) - (1 / D) • u) = 0
    rw [inner_sub_right, EuclideanSpace.inner_single_right, inner_smul_right, huu]
    simp [u, inv_mul_cancel₀ hD]
  let p : Fin (n + 1) → K := fun i =>
    ⟨raw i, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ho i)⟩
  let b : OrthonormalBasis (Fin n) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hdim)
  refine ⟨fun r i => b.repr (p i) r, ?_⟩
  intro i j
  change (∑ r : Fin n, b.repr (p i) r * b.repr (p j) r) = _
  rw [← inner_eq_sum, b.repr.inner_map_map]
  change inner ℝ (raw i) (raw j) = _
  conv_lhs => rw [show raw i = EuclideanSpace.single i (1 : ℝ) - (1 / D) • u from rfl]
  rw [inner_sub_left, inner_smul_left, ho, mul_zero, sub_zero, EuclideanSpace.inner_single_left]
  have hr : raw j i = (if j = i then 1 else 0) - 1 / D := by
    change (EuclideanSpace.single j (1 : ℝ)) i - (1 / D) * u i = _
    rw [EuclideanSpace.single_apply]
    simp [u, eq_comm]
  rw [hr]
  simp [D, eq_comm]

#print axioms exists_simplex_encoder

end MAIS.O4SimplexEncoder
