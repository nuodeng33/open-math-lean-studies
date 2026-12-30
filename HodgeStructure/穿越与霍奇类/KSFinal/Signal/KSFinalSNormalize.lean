import KSFinalSPorts

namespace KSFinal
noncomputable section
namespace Signal
open Forms


variable {I N : Type} [Fintype N] [DecidableEq N]
   (F : Family ℚ I (Square ℚ N)) (C : (Square ℚ N)ˣ)
   (hc : C.val.transpose = -C.val)
   (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (B : TraceFrame F.Z (tr ℚ N) 4)

variable [DecidableEq I] [Fintype I] (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)
include hf hd hn

theorem normalized_same (j : I) (i k : Fin 4) (x : Square ℚ N) :
    tr ℚ N 1 • reduce F C hc B j (reduce F C hc B j x*B.b k*B.w i) =
      if i=k then reduce F C hc B j x else 0 := by
  have hr : tr ℚ N 1 ≠ 0 := by
    rw [show tr ℚ N 1 = (32:ℕ) by rw [← hn]; exact Matrix.trace_one]
    norm_num
  rw [mul_assoc,entrance_same F C hc hf B hd hn j x _ (F.Z.mul_mem (B.hb k) (B.hw i)),
    smul_smul,mul_div_cancel₀ _ hr,trace_dual F B (F.nine_center C hc hf hd hn).1 i k]
  split <;> simp

theorem normalized_other (j : I) (i k : Fin 4) (x : Square ℚ N) :
    reduce F C hc B j (F.E j*reduce F C hc B j x*B.b k*B.w i)=0 := by
  rw [mul_assoc _ (B.b k) (B.w i),
    entrance_flip F C hc hf B hd hn j x _ (F.Z.mul_mem (B.hb k) (B.hw i))]

/-- Both ends come from the background, and the same eight indices
    work for every charged rational operator. -/
theorem port_pair (j : I) (p q : Port) :
    leave F C hc B j p * enter F C hc B j q =
      if p=q then reduce F C hc B j else 0 := by
  let R := reduce F C hc B j
  apply LinearMap.ext
  intro x
  cases p with
  | inl i =>
    cases q with
    | inl k =>
      simp only [Sum.inl.injEq]
      change R ((tr ℚ N 1 • (R x*B.b k))*B.w i)=(if i=k then R else 0) x
      have h : (if i=k then R else 0) x = if i=k then R x else 0 := by split <;> rfl
      rw [smul_mul_assoc,map_smul,h]
      exact normalized_same F C hc hf B hd hn j i k x
    | inr k =>
      rw [ite_eq_right (by simp : (Sum.inl i:Port) ≠ Sum.inr k)]
      change R ((tr ℚ N 1 • ((F.ν j)⁻¹ • (F.E j*R x*B.b k)))*B.w i)=0
      rw [smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,
        normalized_other F C hc hf B hd hn j i k x,smul_zero,smul_zero]
  | inr i =>
    cases q with
    | inl k =>
      rw [ite_eq_right (by simp : (Sum.inr i:Port) ≠ Sum.inl k)]
      change R (F.E j*((tr ℚ N 1 • (R x*B.b k))*B.w i))=0
      rw [smul_mul_assoc,mul_smul_comm,map_smul,← mul_assoc,← mul_assoc,
        normalized_other F C hc hf B hd hn j i k x,smul_zero]
    | inr k =>
      simp only [Sum.inr.injEq]
      change R (F.E j*((tr ℚ N 1 • ((F.ν j)⁻¹ • (F.E j*R x*B.b k)))*B.w i))=
        (if i=k then R else 0) x
      have h : (if i=k then R else 0) x = if i=k then R x else 0 := by split <;> rfl
      rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,← mul_assoc,
        ← mul_assoc,← mul_assoc,F.sq,smul_mul_assoc,one_mul,smul_mul_assoc,smul_mul_assoc,
        inv_smul_smul₀ (F.nz j),map_smul,h]
      exact normalized_same F C hc hf B hd hn j i k x

theorem enter_right (j : I) (p : Port) :
    enter F C hc B j p*reduce F C hc B j=enter F C hc B j p := by
  cases p <;>
    simp only [enter,Sum.elim_inl,Sum.elim_inr,smul_mul_assoc,mul_assoc,
      idempotent F C hc hf B hd hn j]

theorem leave_left (j : I) (p : Port) :
    reduce F C hc B j*leave F C hc B j p=leave F C hc B j p := by
  cases p <;>
    simp only [leave,Sum.elim_inl,Sum.elim_inr,← mul_assoc,
      idempotent F C hc hf B hd hn j]

end Signal
end
end KSFinal
