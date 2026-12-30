import IsoFrameMarked
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace IsoFrame.Bridge

open Matrix

abbrev RC := Marked.Index → ℂ
abbrev P := ℂ × RC

def gramC : Matrix Marked.Index Marked.Index ℂ := Marked.gram.map fun z => (z : ℂ)
def pairC : LinearMap.BilinForm ℂ RC := gramC.toBilin'

theorem gramC_det : gramC.det = 1 := by
  rw [gramC, ← Int.cast_det, Marked.gram_det, Int.cast_one]

theorem pairC_symm (x y : RC) : pairC x y = pairC y x := by
  have hs : gramC.IsSymm := Marked.gram_symm.map _
  simp only [pairC, Matrix.toBilin'_apply']
  exact hs.dotProduct_mulVec_comm

theorem pairC_nd : pairC.Nondegenerate :=
  (Matrix.Nondegenerate.of_det_ne_zero (show gramC.det ≠ 0 by rw [gramC_det]; exact one_ne_zero)).toBilin'

theorem pairC_cast (x y : Marked.R) :
    pairC (fun i => x i) (fun i => y i) = (Marked.pair x y : ℂ) := by
  rw [pairC, Matrix.toBilin'_apply, Marked.pair, Matrix.toBilin'_apply]
  simp [gramC]

/-- Both surfaces use the same form after scaling the primitive line. -/
def primitive (d : ℂ) : LinearMap.BilinForm ℂ P :=
  LinearMap.mk₂ ℂ (fun x y : P => -(x.1 * y.1) / (2 * d) + pairC x.2 y.2)
    (by intros; simp; ring)
    (by intros; simp; ring)
    (by intros; simp; ring)
    (by intros; simp; ring)

theorem primitive_apply (d : ℂ) (x y : P) :
    primitive d x y = -(x.1 * y.1) / (2 * d) + pairC x.2 y.2 := rfl

theorem primitive_symm (d : ℂ) (x y : P) : primitive d x y = primitive d y x := by
  rw [primitive_apply, primitive_apply, pairC_symm, mul_comm x.1 y.1]

theorem primitive_separating (d : ℂ) (hd : d ≠ 0) : (primitive d).SeparatingLeft := by
  intro x hx
  apply Prod.ext
  · have h := hx (1, 0)
    simpa [primitive_apply, div_eq_zero_iff, hd] using h
  · apply pairC_nd.1
    intro y
    simpa [primitive_apply] using hx (0, y)

theorem rank_P : Module.finrank ℂ P = 21 := by
  rw [Module.finrank_prod, Module.finrank_pi]
  simp [Marked.Index]

/-- The same bilinear orthogonal coordinates are used on the primitive parts of both factors. -/
theorem exists_standard (d : ℂ) (hd : d ≠ 0) :
    ∃ e : P ≃ₗ[ℂ] (Fin 21 → ℂ), ∀ x y, e x ⬝ᵥ e y = primitive d x y := by
  let : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  have ha : QuadraticMap.associated (primitive d).toQuadraticMap = primitive d :=
    QuadraticMap.associated_left_inverse ℂ (primitive_symm d)
  have hq : (QuadraticMap.associated (primitive d).toQuadraticMap).SeparatingLeft := by
    rw [ha]
    exact primitive_separating d hd
  have h := QuadraticForm.equivalent_weightedSumSquares_of_isAlgClosed
    (primitive d).toQuadraticMap hq
  rw [rank_P] at h
  obtain ⟨e⟩ := h
  have diag (x : P) : e x ⬝ᵥ e x = primitive d x x := by
    simpa only [dotProduct, QuadraticMap.weightedSumSquares_apply, Pi.one_apply, one_smul,
      LinearMap.BilinMap.toQuadraticMap_apply] using e.map_app x
  refine ⟨e.toLinearEquiv, ?_⟩
  intro x y
  change e x ⬝ᵥ e y = _
  have hxy := diag (x + y)
  rw [map_add, add_dotProduct, dotProduct_add, dotProduct_add, diag, diag,
    dotProduct_comm (e y) (e x), map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply, primitive_symm d y x] at hxy
  linear_combination hxy / 2

def standard (d : ℂ) : P ≃ₗ[ℂ] (Fin 21 → ℂ) :=
  if hd : d ≠ 0 then (exists_standard d hd).choose else (exists_standard 1 one_ne_zero).choose

theorem standard_dot (d : ℂ) (hd : d ≠ 0) (x y : P) :
    standard d x ⬝ᵥ standard d y = primitive d x y := by
  rw [standard, dite_eq_left hd]
  exact (exists_standard d hd).choose_spec x y

end IsoFrame.Bridge
