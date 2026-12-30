module

public import LogRank.TileDualBasis

/-! The squared determinant of a mixed Gram matrix in a full basis.
When the second block is orthogonal, the remaining factor is integral. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k m : ℕ}
open Module

theorem mass_sq (v : Fin n → E) : mass v ^ 2 = (gram ℝ v).det := by
  change (Real.sqrt (gram ℝ v).det)^2 = _
  apply Real.sq_sqrt
  by_cases h : (gram ℝ v).det = 0
  · exact h.ge
  exact (Matrix.posDef_gram_of_linearIndependent
    (Matrix.linearIndependent_of_det_gram_ne_zero h)).det_pos.le

private theorem mixed_det {I : Type} [Fintype I] [DecidableEq I]
    (c : Basis I ℝ E) (v : I → E) :
    (Matrix.of fun i j => inner ℝ (v i) (c j)).det ^ 2 =
      (gram ℝ v).det * (gram ℝ c).det := by
  let A := (c.toMatrix v)ᵀ
  let B := Matrix.of fun i j => inner ℝ (v i) (c j)
  have hA (i : I) : (∑ j, A i j • c j) = v i := c.sum_repr (v i)
  have hB : B = A * gram ℝ c := by
    ext i j
    rw [Matrix.mul_apply,show B i j = inner ℝ (v i) (c j) from rfl,← hA i,sum_inner]
    apply sum_congr rfl
    intro t _
    exact real_inner_smul_left _ _ _
  have hC : gram ℝ v = B * Aᵀ := by
    ext i j
    rw [gram_apply,Matrix.mul_apply,← hA j,inner_sum]
    apply sum_congr rfl
    intro t _
    exact (real_inner_smul_right _ _ _).trans (mul_comm _ _)
  change B.det ^ 2 = _
  rw [hC,det_mul,det_transpose A,hB,det_mul]
  ring

theorem block_det (c : Basis (Fin k ⊕ Fin m) ℝ E)
    (w : Fin k → E) (u : Fin m → E) (hu : ∀ i, c (.inr i) = u i)
    (ho : ∀ i j, inner ℝ (w i) (u j) = 0)
    (hw : ∀ i j, ∃ z : ℤ, inner ℝ (w i) (c (.inl j)) = z) :
    ∃ d : ℤ, ((d:ℝ) * (gram ℝ u).det)^2 =
      (gram ℝ w).det * (gram ℝ u).det * (gram ℝ c).det := by
  choose a ha using hw
  let M : Matrix (Fin k) (Fin k) ℤ := Matrix.of a
  let N := Matrix.of fun i j => inner ℝ (u i) (c (.inl j))
  let v := Sum.elim w u
  have hB : (Matrix.of fun i j => inner ℝ (v i) (c j)) =
      Matrix.fromBlocks ((Int.castRingHom ℝ).mapMatrix M) 0 N (gram ℝ u) := by
    ext i j
    cases i <;> cases j <;> simp [v,ha,ho,hu,N,M]
  have hC : gram ℝ v = Matrix.fromBlocks (gram ℝ w) 0 0 (gram ℝ u) := by
    ext i j
    have h (j i) : inner ℝ (u j) (w i) = 0 := (real_inner_comm _ _).trans (ho _ _)
    cases i <;> cases j <;> simp [v,ho,h]
  have h := mixed_det c v
  rw [hB,hC,det_fromBlocks_zero₁₂,det_fromBlocks_zero₁₂,← RingHom.map_det] at h
  exact ⟨M.det,h⟩

end LogRank.Tile
