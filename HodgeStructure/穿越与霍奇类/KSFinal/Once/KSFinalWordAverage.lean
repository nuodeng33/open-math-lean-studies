import KSFinalNineFrame

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

open Forms
namespace Family
variable {N : Type*} [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K]
    (F : Family K I (Square K N)) (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
    (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)

include hf hd hn

/-- After the distinguished commutant is used, the only surviving
    self-adjoint signs have weight divisible by four. -/
theorem word_average [DecidableEq K] (B : TraceFrame F.Z (tr K N) 4)
    (s : Finset I) (x : Square K N)
    (hx : F.signs s x) (he : (adjoint C hc).ρ x = x) (hs : s.card % 2 = 0) :
    B.average x = if revSign K s.card = 1 then x else 0 := by
  let J := adjoint C hc
  have ht : tr K N 1 = (32:ℕ) := by rw [← hn]; exact Matrix.trace_one
  have ht' : tr K N 1 ≠ 0 := by rw [ht];norm_num
  have hr : ((4:ℕ):K) ≠ 0 := by norm_num
  have hz := (F.nine_center C hc hf hd hn).2.1
  let u := F.word s
  let z : F.Z := ⟨(u⁻¹).val*x,F.strip s x (by rw [show label s = s by simp [label,hs]];exact hx)⟩
  have heq : (F.word s).val * z.val = x := Units.mul_inv_cancel_left u x
  have hh : revSign K s.card • (J.ρ z.val) = z.val := by
    have h := F.center_adj_word J hf s z
    rw [heq,he,← heq,← mul_smul_comm] at h
    exact (F.word s).isUnit.mul_left_cancel h.symm
  have hmove (y) (hy : y ∈ F.Z) : y * (F.word s).val = (F.word s).val * y :=
    (F.commute_letters y (fun i => (F.τ_fixed i _).mp ((F.mem_Z _).mp hy i))
      s.toList).symm
  rw [← heq,B.average_left _ _ hmove]
  split
  · rename_i hv
    rw [hv,one_smul] at hh
    obtain ⟨a,ha⟩ := F.common_scalar C hc hf (Or.inr hd) hn _ z.property hh
    have hb : B.average z.val = z.val := by
      apply B.average_fixes Matrix.trace_mul_comm hz ht' hr
      intro w _
      rw [← ha,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
    rw [hb]
  · rename_i hv
    have htr := congrArg (tr K N) hh
    have hJ : tr K N (J.ρ z.val) = tr K N z.val := adjoint_trace C hc _
    rw [map_smul,hJ,smul_eq_mul] at htr
    have h0 : tr K N z.val = 0 := by
      by_contra hnz
      exact hv (mul_right_cancel₀ hnz (htr.trans (one_mul _).symm))
    rw [B.average_scalar Matrix.trace_mul_comm hz ht' hr _ z.property,h0,zero_div,
      zero_smul,mul_zero]

end Family

end
end KSFinal
