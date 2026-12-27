module

public import FixedXC.Plucker
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Triangular interpolation by ordered anchor determinants. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC

open Matrix
variable {r : ℕ}

/-- The linear functional represented by a determinant with one free row. -/
def anchorForm (L R : Fin r → Row r) (i : Fin r) : Row r →ₗ[ℝ] ℝ :=
  rowForm (Matrix.of fun s ↦ if s < i then L s else R s) i

theorem anchorForm_apply (L R : Fin r → Row r) (i : Fin r) (x : Row r) :
    anchorForm L R i x = anchor L R i x := by
  unfold anchorForm anchor
  rw [rowForm_apply]
  congr 1
  ext s j
  by_cases h : s = i
  · simp [h]
  · simp [h]

/-- A left anchor before the free slot already appears among the fixed rows. -/
theorem anchor_zero_of_lt (L R : Fin r → Row r) {i j : Fin r} (h : i < j) :
    anchor L R j (L i) = 0 := by
  unfold anchor
  apply det_zero_of_row_eq h.ne
  funext k
  simp [h]

private theorem anchor_left_det (L R : Fin r → Row r)
    (h : ∀ i, anchor L R i (L i) ≠ 0) :
    (Matrix.of L).det ≠ 0 := by
  cases r with
  | zero => simp
  | succ r =>
    have he : anchor L R (Fin.last r) (L (Fin.last r)) = (Matrix.of L).det := by
      unfold anchor
      congr 1
      ext i j
      rcases lt_or_eq_of_le (Fin.le_last i) with hi | hi
      · simp [hi]
      · simp [hi]
    exact he ▸ h _

/-- The anchor functionals span all linear tests. We solve the triangular interpolation
system on the left anchors and then extend the identity to every row. -/
theorem anchor_span (L R : Fin r → Row r) (h : ∀ i, anchor L R i (L i) ≠ 0)
    (σ : ℝ) (hs : σ ≠ 0) (w : Row r) :
    ∃ c : Fin r → ℝ, ∀ x : Row r, (∑ j, x j * w j) = ∑ j, σ * anchor L R j x * c j := by
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ σ * anchor L R j (L i)
  have ht : A.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [A, anchor_zero_of_lt L R hij]
  have ha : A.det ≠ 0 := ht.det_ne_zero_iff.mpr (fun i ↦ mul_ne_zero hs (h i))
  let f : Row r →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x ⬝ᵥ w
      map_add' := fun x y ↦ add_dotProduct x y w
      map_smul' := fun s x ↦ smul_dotProduct s x w }
  let y : Row r := fun i ↦ f (L i)
  let c := A.det⁻¹ • A.cramer y
  have hc : A *ᵥ c = y := by
    unfold c
    rw [mulVec_smul, mulVec_cramer, inv_smul_smul₀ ha]
  let g : Row r →ₗ[ℝ] ℝ := ∑ j, (c j * σ) • anchorForm L R j
  have hg : ∀ x, g x = ∑ j, σ * anchor L R j x * c j := by
    intro x
    simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, anchorForm_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hfg : ∀ i, f (L i) = g (L i) := by
    intro i
    rw [hg]
    exact (congrFun hc i).symm
  refine ⟨c, fun x ↦ ?_⟩
  rw [← hg]
  change f x = g x
  apply mul_left_cancel₀ (anchor_left_det L R h)
  rw [cramer_evaluation, cramer_evaluation]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (((Matrix.of L).updateRow i x).det * ·) (hfg i)

end FixedXC
