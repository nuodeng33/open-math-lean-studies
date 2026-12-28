import Chapter10Matrix101Core
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The column replacement at an ordinary fold over the residue field. -/
namespace MF25.Tables101
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000

def restore {n : ℕ} (a : Mat n 39) (old : Fin n → K) : Mat n 39 :=
  Matrix.of fun i j => if j = 37 then old i else a i j

theorem fold (a : Mat 39 39) (old z : Fin 39 → K) (det : a.det ≠ 0)
    (ker : (restore a old).mulVec z = 0) (unit : z 37 = 1) :
    (restore a old).mulVecLin.ker = Submodule.span K {z} ∧
    (restore a old).rank = 38 ∧ a.col 37 ∉ (restore a old).mulVecLin.range := by
  have inj : Function.Injective a.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (a.isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr det))
  have move (x : Fin 39 → K) :
      a.mulVec (x - x 37 • z) = (restore a old).mulVec x := by
    have hz : (x - x 37 • z) 37 = 0 := by simp [unit]
    calc
      _ = (restore a old).mulVec (x - x 37 • z) := by
        funext i
        simp only [Matrix.mulVec,dotProduct]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = 37
        · subst j
          rw [hz,mul_zero,mul_zero]
        · simp [restore,h]
      _ = _ := by rw [mulVec_sub,mulVec_smul,ker,smul_zero,sub_zero]
  have shape : (restore a old).mulVecLin.ker = Submodule.span K {z} := by
    ext x
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Submodule.mem_span_singleton]
    constructor
    · intro h
      refine ⟨x 37, (sub_eq_zero.mp (inj ?_)).symm⟩
      rw [move,h,mulVec_zero]
    · rintro ⟨c,rfl⟩
      rw [mulVec_smul,ker,smul_zero]
  refine ⟨shape,?_,?_⟩
  · have nz : z ≠ 0 := fun h => by simp [h] at unit
    have eq := (restore a old).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,shape,finrank_span_singleton nz,
      Module.finrank_pi,Fintype.card_fin] at eq
    exact Nat.succ.inj eq
  · rintro ⟨x,h⟩
    rw [Matrix.mulVecLin_apply,← move] at h
    have hx : x - x 37 • z = Pi.single 37 1 := inj (by rw [h,mulVec_single_one])
    have hc := congrFun hx 37
    simp [unit] at hc

/-- The dual vector extracting the quadratic coefficient from samples at 0 through 14. -/
def quadraticWeight : Fin 15 → K := ![26, 70, 73, 32, 79, 98, 44, 5, 66, 3, 35, 11, 2, 2, 60]

theorem moments (j : Fin 15) :
    (∑ i : Fin 15, quadraticWeight i * (i.val : K) ^ j.val) =
      if j.val = 2 then 1 else 0 := by
  fin_cases j <;> decide +kernel

def quadratic {n : ℕ} (sample : Mat 15 n) (j : Fin n) : K :=
  ∑ i, quadraticWeight i * sample i j

theorem interpolation {n : ℕ} (sample : Mat 15 n) (j : Fin n) (p : Fin 15 → K)
    (h : ∀ i, sample i j = ∑ k : Fin 15, (i.val : K) ^ k.val * p k) :
    quadratic sample j = p 2 := by
  unfold quadratic
  simp_rw [h,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,moments]
  have idx (k : Fin 15) : k.val = 2 ↔ k = 2 := ⟨fun h => Fin.ext h, by intro h; rw [h]; rfl⟩
  simp [idx]

#print axioms fold
#print axioms moments
#print axioms interpolation
end MF25.Tables101
