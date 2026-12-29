module

public import LogRank.SlotFidelityTrace

/-! The Powers–Størmer inequality for finite real positive matrices.
Diagonalizing the difference alone suffices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotFidelity

open Finset Matrix Angle BinaryGrowth
variable {I : Type} [Fintype I] {A B O : Matrix I I ℝ}

private theorem diag_lower [DecidableEq I] (ha : A.PosSemidef) (hb : B.PosSemidef)
    {d : I → ℝ} (hd : A-B = diagonal d) :
    ∃ E : Matrix I I ℝ, PolarTest Eᵀ ∧
      ((A-B)*(A-B)).trace ≤ ((A*A-B*B)*E).trace := by
  let s := fun i => if 0 ≤ d i then (1:ℝ) else -1
  have hs : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal]
    have he : (fun i => s i * s i) = fun _ => (1:ℝ) := by
      funext i
      unfold s
      split <;> norm_num
    rw [he, diagonal_one]
  refine ⟨diagonal s, PolarTest.of_projection ?_, ?_⟩
  · simp only [diagonal_transpose, hs, Matrix.one_mul]
  have he : A*A-B*B = (A-B)*A + B*(A-B) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
  rw [he, hd, Matrix.trace, Matrix.trace]
  apply sum_le_sum
  intro i _
  have h : A i i - B i i = d i := by
    simpa using congrArg (fun M => M i i) hd
  simp only [diag_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    diagonal_apply_eq]
  unfold s
  split
  · rename_i hp
    linarith only [congrArg (fun x : ℝ => d i * x) h, mul_nonneg hp (hb.diag_nonneg (i := i))]
  · rename_i hp
    linarith only [congrArg (fun x : ℝ => d i * x) h,
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (ha.diag_nonneg (i := i))]

private theorem trace_turn [DecidableEq I] (ho : O * Oᵀ = 1) (M N : Matrix I I ℝ) :
    ((Oᵀ * M * O) * (Oᵀ * N * O)).trace = (M * N).trace := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc O, ← Matrix.mul_assoc O, ho,
    Matrix.one_mul, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ho, Matrix.one_mul]

theorem powers_stormer (ha : A.PosSemidef) (hb : B.PosSemidef) :
    mass (A-B) ≤ nuclear (A*A-B*B) := by
  classical
  have h : (A-B).IsHermitian := ha.isHermitian.sub hb.isHermitian
  let O := (h.eigenvectorUnitary : Matrix I I ℝ)
  have ho : O * Oᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self _
  have hi : Oᵀ * O = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  let d := h.eigenvalues
  have hd : Oᵀ * A * O - Oᵀ * B * O = diagonal d := by
    have hx : A-B = O * diagonal d * Oᵀ := rebuilt h
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hx, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hi, Matrix.one_mul, Matrix.mul_assoc, hi, Matrix.mul_one]
  have h₁ : (Oᵀ * A * O).PosSemidef := by simpa only [transpose_transpose] using sandwich ha Oᵀ
  have h₂ : (Oᵀ * B * O).PosSemidef := by simpa only [transpose_transpose] using sandwich hb Oᵀ
  obtain ⟨E, he, ht⟩ := diag_lower h₁ h₂ hd
  have hx (P : Matrix I I ℝ) : Oᵀ * P * O * (Oᵀ * P * O) = Oᵀ * (P * P) * O := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc O, ← Matrix.mul_assoc O, ho,
      Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [hx, hx, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub,
    trace_turn ho, Matrix.mul_assoc (Oᵀ * _) O E] at ht
  have hp : PolarTest O := PolarTest.of_projection (by rw [ho, Matrix.one_mul])
  have hq : PolarTest (O * E)ᵀ := by
    intro J _ U
    rw [transpose_mul, ← Matrix.mul_assoc]
    exact (SwapDual.flip hp _).trans (he U)
  rw [mass, transpose_sub, sym ha, sym hb]
  exact ht.trans (trace_compress _ (SwapDual.flip (SwapDual.flip hp)) hq)

end LogRank.SlotFidelity
