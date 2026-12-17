module

public import CompressionChart

@[expose] public section

/-! Exact commutator relation for the physical mark of §3.1 (5). It
applies before taking either of the two successive separation limits. -/
open Matrix
open scoped BigOperators

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def physicalShifted (c d : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal d * physicalK c - 1

theorem physical_mark_commutator (c d : ι → ℝ) (hc : Function.Injective c) :
    physicalShifted c d * diagonal c - diagonal c * physicalShifted c d =
      diagonal d - vecMulVec d (1 : ι → ℝ) := by
  ext i j : 1
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply]
  change _ = _ - d i * (1 : ι → ℝ) j
  simp only [Pi.one_apply,mul_one]
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,sub_self,mul_comm,sub_self]
  · rw [Matrix.diagonal_apply_ne _ h,zero_sub]
    have H : physicalShifted c d i j = d i * (c i-c j)⁻¹ := by
      simp [physicalShifted,physicalK,ordinaryL,Matrix.sub_apply, Matrix.diagonal_mul,
        Matrix.one_apply_ne h,h]
    rw [H]
    have hv : c i - c j ≠ 0 := sub_ne_zero.mpr (hc.ne h)
    field_simp [hv]
    ring

theorem trace_rank_one (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    trace (A * vecMulVec d (1 : ι → ℝ)) = ∑ i, (A *ᵥ d) i := by
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.vecMulVec]

theorem physical_mark_trace (c d : ι → ℝ) (hc : Function.Injective c) (k : ℕ) :
    (∑ i, (((physicalShifted c d)^k) *ᵥ d) i) =
      trace ((physicalShifted c d)^k * diagonal d) := by
  let N := physicalShifted c d
  let C := diagonal c
  have h0 : trace (N^k*(N*C-C*N)) = 0 := by
    rw [Matrix.mul_sub,Matrix.trace_sub, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle' (N^k) C N, ← Matrix.mul_assoc N (N^k) C, ← pow_succ, ← pow_succ',sub_self]
  rw [show N*C-C*N = diagonal d-vecMulVec d (1 : ι → ℝ) from physical_mark_commutator c d hc,
    Matrix.mul_sub,Matrix.trace_sub,trace_rank_one] at h0
  exact (sub_eq_zero.mp h0).symm

#print axioms IE28.physical_mark_trace

end
end IE28
