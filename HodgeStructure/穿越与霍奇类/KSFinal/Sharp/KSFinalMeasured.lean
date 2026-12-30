import KSFinalCost

namespace KSFinal
noncomputable section

variable {K I N : Type*} [Field K] [Fintype N] [DecidableEq N]

namespace Forms

open Polynomial

variable [Fintype I] [DecidableEq I] [Invertible (2:K)] [CharZero K]
    (F : Family K I (Square K N)) (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
include hf

/-- An observable count independent of the representation dimension. -/
theorem axis_count [Nontrivial I] [Nonempty N] :
    measure C hc (packet F C) 1 = (-(2*(Fintype.card I:K))) • (1:Square K N) := by
  have h1 : tr K N 1 = (Fintype.card N:K) := Matrix.trace_one
  have hne : tr K N 1 ≠ 0 := by rw [h1]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [observe_packet F C hc hf hne]
  apply F.read_count (tr K N) Matrix.trace_mul_comm
  rw [adjoint_val,Matrix.transpose_one,mul_one,Units.inv_mul]

/-- Degree of a one-variable recovery polynomial for the actual compressed
    measurement, with a dimension bound not depending on the number of axes. -/
theorem measured_degree (hn : 4 < Fintype.card N) :
    ∃ p : Polynomial K,
      aeval (measure C hc (packet F C)) p * (adjoint C hc).mask = F.proj (tr K N) ∧
      p.natDegree = Fintype.card I + 1 ∧
      p.natDegree ≤ Nat.log 2 (Fintype.card N * Fintype.card N) + 2 := by
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  have h1 : tr K N 1 = (Fintype.card N:K) := Matrix.trace_one
  have hne : tr K N 1 ≠ 0 := by rw [h1]; exact Nat.cast_ne_zero.mpr (by omega)
  let d := Fintype.card I
  let l := signSpectrum K d
  let c := filterValue (signal K d (Fintype.card N)) l
  have hne' : c ≠ 0 := filter_ne _ _ (signal_separated _ _ hn)
  have hdeg : (Polynomial.C c⁻¹ * filterPoly l).natDegree = d+1 := by
    rw [natDegree_C_mul (inv_ne_zero hne'),filter_degree]
    simp [l,signSpectrum]
  refine ⟨Polynomial.C c⁻¹ * filterPoly l,?_,hdeg,?_⟩
  · rw [observe_packet F C hc hf hne,map_mul,aeval_C,run_as_polynomial,mul_assoc,
      F.read_axes (tr K N) Matrix.trace_mul_comm h1 hn (adjoint C hc)
        (fun i => (adjoint_fixed C hc _).mpr (hf i)) (adjoint_trace C hc),
      ← Algebra.smul_def]
    exact inv_smul_smul₀ hne' _
  · rw [hdeg]
    have h := F.size_log
    rw [Module.finrank_matrix,Module.finrank_self,mul_one] at h
    exact h

end Forms
end
end KSFinal
