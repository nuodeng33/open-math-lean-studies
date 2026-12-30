import KSFinalIdentify

namespace KSFinal
noncomputable section

variable {K I N : Type*} [Field K] [Fintype N] [DecidableEq N]

namespace Forms

variable [Fintype I] [DecidableEq I] [Invertible (2 : K)] [CharZero K]
    (F : Family K I (Square K N)) (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

omit [CharZero K] in
theorem measure_zero (x : Square K N) : measure C hc 0 x = 0 := by
  rw [measure_val]
  have h (y : Square K N) : contraction (0 : Fourth K N) y = 0 := by
    ext i j
    simp [contraction]
  rw [h,mul_zero,neg_zero]

include hc in
theorem packet_nonzero (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
    (hn : 4 < Fintype.card N) (i : I) :
    packet F C ≠ 0 := by
  have h1 : tr K N 1 = (Fintype.card N:K) := Matrix.trace_one
  have hne : tr K N 1 ≠ 0 := by rw [h1]; exact Nat.cast_ne_zero.mpr (by omega)
  have hα : signal K (Fintype.card I) (Fintype.card N) ≠ 0 := by
    intro h
    have h' : ((Fintype.card N + 2*Fintype.card I:ℕ) : K) = ↑(4:ℕ) := by
      push_cast
      exact sub_eq_zero.mp h
    have := Nat.cast_injective (R := K) h'
    omega
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  intro hzero
  have h := DFunLike.congr_fun (observe_packet F C hc hf hne) (F.E i)
  change measure C hc (packet F C) (F.E i) =
    F.response (tr K N) ((adjoint C hc).mask (F.E i)) at h
  rw [hzero,measure_zero,(adjoint C hc).mask_fixed ((adjoint_fixed C hc _).mpr (hf i)),
    F.response_eigen (tr K N) Matrix.trace_mul_comm h1 hn] at h
  exact (smul_ne_zero hα (F.isUnit i).ne_zero) h.symm

end Forms
end
end KSFinal
