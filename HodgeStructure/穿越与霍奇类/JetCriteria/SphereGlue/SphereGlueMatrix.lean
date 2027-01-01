import SphereGlueSquare
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Lift a congruence mod the square to an explicit matrix.
The determinant is the local projector. -/
noncomputable section
namespace SphereGlue

open Matrix

variable {R K : Type*} [CommRing R] [Fintype K] [DecidableEq K]

theorem lift_matrix {f F : K → R} (h : ∀ k, F k - f k ∈ rows f ^ 2) :
    ∃ M : Matrix K K R,
      M *ᵥ f = F ∧ (Ideal.Quotient.mk (rows f)).mapMatrix M = 1 := by
  choose c hc hd using fun k => square_row (h k)
  let B := Matrix.of c
  refine ⟨1 + B, ?_, ?_⟩
  · rw [Matrix.add_mulVec, Matrix.one_mulVec]
    funext k
    change f k + (∑ j, c k j * f j) = F k
    rw [hd, add_sub_cancel]
  · let q := Ideal.Quotient.mk (rows f)
    have hz : q.mapMatrix B = 0 := by
      ext i j
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hc i j)
    change q.mapMatrix (1 + B) = 1
    rw [map_add, map_one, hz, add_zero]

theorem det_annihilates (f : K → R) (M : Matrix K K R) {x : R} (hx : x ∈ rows f) :
    M.det * x ∈ rows (M *ᵥ f) := by
  have hj (j : K) : M.det * f j ∈ rows (M *ᵥ f) := by
    have h : M.det * f j = (M.adjugate *ᵥ (M *ᵥ f)) j := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [h]
    exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨M.adjugate j, rfl⟩
  obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
  rw [← hv, Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_left_comm]
  exact (rows _).mul_mem_left _ (hj j)

theorem projector {f F : K → R} (h : ∀ k, F k - f k ∈ rows f ^ 2) :
    ∃ b : R, b - 1 ∈ rows f ∧ ∀ x ∈ rows f, b * x ∈ rows F := by
  classical
  obtain ⟨M, hM, hq⟩ := lift_matrix h
  refine ⟨M.det, Ideal.Quotient.eq.mp ?_, ?_⟩
  · rw [RingHom.map_det, hq, Matrix.det_one, map_one]
  · intro x hx
    rw [← hM]
    exact det_annihilates f M hx

end SphereGlue
