import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Row efficiencies for O4

A matrix supported on a projected subspace has total diagonal row efficiency
bounded by the projection trace. This estimate uses only finite
Cauchy–Schwarz and the symmetric idempotent matrix identities.
-/

open scoped BigOperators

namespace MAIS.O4RowEfficiency

noncomputable section

variable {ι : Type*} [Fintype ι]

def rowNormSq (G : Matrix ι ι ℝ) (i : ι) : ℝ :=
  ∑ j, G i j ^ 2

/-- The affine efficiency associated to a row's diagonal coefficient.
Lean's division convention assigns a zero row efficiency zero. -/
def rowEfficiency (G : Matrix ι ι ℝ) (i : ι) : ℝ :=
  G i i ^ 2 / rowNormSq G i

private theorem rowNormSq_nonneg (G : Matrix ι ι ℝ) (i : ι) : 0 ≤ rowNormSq G i :=
  Finset.sum_nonneg fun j _ => sq_nonneg (G i j)

theorem projection_diagonal_eq_rowNormSq {P : Matrix ι ι ℝ}
    (hP : P.transpose = P) (hPP : P * P = P) (i : ι) :
    P i i = rowNormSq P i := by
  have hdiag : (P * P) i i = P i i := by rw [hPP]
  rw [Matrix.mul_apply] at hdiag
  calc
    P i i = ∑ j, P i j * P j i := hdiag.symm
    _ = rowNormSq P i := by
      apply Finset.sum_congr rfl
      intro j _
      have h : P j i = P i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hP
      rw [h, pow_two]

theorem diagonal_sq_le_rowNormSq_mul_projection_diagonal {G P : Matrix ι ι ℝ}
    (hP : P.transpose = P) (hPP : P * P = P) (hGP : G * P = G) (i : ι) :
    G i i ^ 2 ≤ rowNormSq G i * P i i := by
  have hdiag : (G * P) i i = G i i := by rw [hGP]
  rw [Matrix.mul_apply] at hdiag
  have hcol : (∑ j, P j i ^ 2) = rowNormSq P i := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (· ^ 2) (congrArg (fun M : Matrix ι ι ℝ => M i j) hP)
  calc
    G i i ^ 2 = (∑ j, G i j * P j i) ^ 2 := congrArg (· ^ 2) hdiag.symm
    _ ≤ rowNormSq G i * (∑ j, P j i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => G i j) (fun j => P j i)
    _ = _ := by rw [hcol, ← projection_diagonal_eq_rowNormSq hP hPP i]

theorem rowEfficiency_le_projection_diagonal {G P : Matrix ι ι ℝ}
    (hP : P.transpose = P) (hPP : P * P = P) (hGP : G * P = G) (i : ι) :
    rowEfficiency G i ≤ P i i := by
  unfold rowEfficiency
  by_cases hzero : rowNormSq G i = 0
  · rw [hzero, div_zero, projection_diagonal_eq_rowNormSq hP hPP i]
    exact rowNormSq_nonneg P i
  · have hpos := lt_of_le_of_ne (rowNormSq_nonneg G i) (fun h => hzero h.symm)
    rw [div_le_iff₀ hpos, mul_comm]
    exact diagonal_sq_le_rowNormSq_mul_projection_diagonal hP hPP hGP i

theorem sum_rowEfficiency_le_trace {G P : Matrix ι ι ℝ}
    (hP : P.transpose = P) (hPP : P * P = P) (hGP : G * P = G) :
    (∑ i, rowEfficiency G i) ≤ P.trace :=
  Finset.sum_le_sum fun i _ => rowEfficiency_le_projection_diagonal hP hPP hGP i

/-- Project onto the range of the transpose to bound the sum of row efficiencies
by the matrix rank. -/
theorem sum_rowEfficiency_le_rank (G : Matrix ι ι ℝ) :
    (∑ i, rowEfficiency G i) ≤ (G.rank : ℝ) := by
  classical
  let b := EuclideanSpace.basisFun ι ℝ
  let Φ := LinearMap.toMatrixOrthonormal b
  let T := Matrix.toLin b.toBasis b.toBasis G.transpose
  let U := LinearMap.range T
  let p : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := U.starProjection
  let P := Φ p
  have hProj : LinearMap.IsProj U p :=
    ⟨U.starProjection_apply_mem, fun _ hx => U.starProjection_eq_self_iff.mpr hx⟩
  have hsym : P.transpose = P := by
    ext i j
    change LinearMap.toMatrixOrthonormal b p j i = LinearMap.toMatrixOrthonormal b p i j
    rw [LinearMap.toMatrixOrthonormal_apply_apply, LinearMap.toMatrixOrthonormal_apply_apply]
    exact (real_inner_comm (p (b i)) (b j)).trans (U.starProjection_isSymmetric (b i) (b j))
  have hPP : P * P = P := by
    change Φ p * Φ p = Φ p
    rw [← map_mul, hProj.isIdempotentElem.eq]
  have hT : Φ T = G.transpose := LinearMap.toMatrix_toLin b.toBasis b.toBasis _
  have hfix : p * T = T := by
    apply LinearMap.ext
    intro x
    exact hProj.map_id _ (LinearMap.mem_range_self T x)
  have hPG : P * G.transpose = G.transpose := calc
    P * G.transpose = Φ p * Φ T := by rw [hT]
    _ = Φ (p * T) := (map_mul Φ p T).symm
    _ = _ := by rw [hfix, hT]
  have hGP : G * P = G := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hsym]
      using congrArg Matrix.transpose hPG
  have hrank : G.rank = Module.finrank ℝ U := calc
    G.rank = G.transpose.rank := (Matrix.rank_transpose G).symm
    _ = _ := Matrix.rank_eq_finrank_range_toLin G.transpose b.toBasis b.toBasis
  calc
    (∑ i, rowEfficiency G i) ≤ P.trace := sum_rowEfficiency_le_trace hsym hPP hGP
    _ = LinearMap.trace ℝ (EuclideanSpace ℝ ι) p :=
      (LinearMap.trace_eq_matrix_trace ℝ b.toBasis p).symm
    _ = (Module.finrank ℝ U : ℝ) := hProj.trace
    _ = (G.rank : ℝ) := congrArg (fun k : ℕ => (k : ℝ)) hrank.symm

/-- One strengthened row bound suffices for the four-feature comparison. -/
theorem quartet_gain_lt (G : Matrix (Fin 4) (Fin 4) ℝ) (hrank : G.rank ≤ 2)
    (F : Fin 4 → ℝ) (A K M : ℝ) (hK : 0 ≤ K) (i₀ : Fin 4)
    (hrow : ∀ i, F i ≤ A + K * (rowEfficiency G i - 2 / 3))
    (hstrong : F i₀ < M + K * rowEfficiency G i₀) :
    (∑ i, F i) < 3 * A + M := by
  let δ := A - 2 * K / 3 - M
  have hsum : (∑ i, (F i + if i = i₀ then δ else 0)) <
      ∑ i, (A + K * (rowEfficiency G i - 2 / 3)) := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i = i₀
      · subst i
        simp only [if_true]
        dsimp [δ]
        linarith
      · simpa [hi] using hrow i
    · refine ⟨i₀, Finset.mem_univ _, ?_⟩
      simp only [if_true]
      dsimp [δ]
      linarith
  have hright : (∑ i, (A + K * (rowEfficiency G i - 2 / 3))) =
      4 * A + K * ((∑ i, rowEfficiency G i) - 8 / 3) := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring_nf
    simp
  rw [Finset.sum_add_distrib, hright] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  have hp : (∑ i, rowEfficiency G i) ≤ 2 :=
    (sum_rowEfficiency_le_rank G).trans (by exact_mod_cast hrank)
  have hk := mul_le_mul_of_nonneg_left hp hK
  dsimp [δ] at hsum
  linarith

end

#print axioms sum_rowEfficiency_le_trace
#print axioms sum_rowEfficiency_le_rank
#print axioms quartet_gain_lt

end MAIS.O4RowEfficiency
