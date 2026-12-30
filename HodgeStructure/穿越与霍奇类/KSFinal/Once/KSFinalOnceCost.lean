import KSFinalNoZero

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



/-- The sole use of R may be precomposed and postcomposed by any
    background expression. -/
def oneUse (j : I) (R P : Module.End K (Square K N)) : Prop :=
  ∃ A ∈ F.zeroReads C hc j, ∃ B ∈ F.zeroReads C hc j, P = A * (R + B)

omit [Invertible (2:K)] [CharZero K] [Fintype I] [DecidableEq I] in
theorem shared_Z (j : I) (z : Square K N) (hz : z ∈ F.Z) : F.shared j z := by
  intro i _ k _
  rw [(F.mem_Z _).mp hz i,(F.mem_Z _).mp hz k]

omit [Invertible (2:K)] [CharZero K] [Fintype I] in
theorem shared_axis (j : I) : F.shared j (F.E j) := by
  intro i hi k hk
  rw [F.τ_letter,F.τ_letter,ite_eq_right hi, ite_eq_right hk]

omit [Invertible (2:K)] [CharZero K] [Fintype I] [DecidableEq I] in
theorem left_right (j : I) (z : Square K N) (hz : F.shared j z) :
    LinearMap.mulLeft K z ∈ F.zeroReads C hc j ∧
    LinearMap.mulRight K z ∈ F.zeroReads C hc j :=
  ⟨Algebra.subset_adjoin (show LinearMap.mulLeft K z ∈ F.coefficients C hc j from
    Or.inr (Or.inr ⟨z,hz,Or.inl rfl⟩)),
    Algebra.subset_adjoin (show LinearMap.mulRight K z ∈ F.coefficients C hc j from
    Or.inr (Or.inr ⟨z,hz,Or.inr rfl⟩))⟩

omit [Invertible (2:K)] [CharZero K] [Fintype I] [DecidableEq I] in
theorem average_mem (j : I) (B : TraceFrame F.Z (tr K N) 4) :
    B.average ∈ F.zeroReads C hc j := by
  have h : B.raw = ∑ i, LinearMap.mulRight K (B.w i) * LinearMap.mulLeft K (B.b i) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    rfl
  rw [TraceFrame.average,h]
  let A := F.zeroReads C hc j
  apply A.smul_mem
  apply A.sum_mem
  intro i _
  exact A.mul_mem (F.left_right C hc j _ (F.shared_Z j _ (B.hw i))).2
    (F.left_right C hc j _ (F.shared_Z j _ (B.hb i))).1

omit [Fintype I] [CharZero K] [Invertible (2:K)] in
theorem line_mem (j : I) : lineMask (F.E j) (F.ν j) ∈ F.zeroReads C hc j := by
  let A := F.zeroReads C hc j
  obtain ⟨hl,hr⟩ := F.left_right C hc j _ (F.shared_axis j)
  exact A.smul_mem (A.sub_mem A.one_mem (A.smul_mem (A.mul_mem hr hl) _)) _

omit [Fintype I] [CharZero K] [DecidableEq I] in
theorem mask_mem (j : I) : (adjoint C hc).mask ∈ F.zeroReads C hc j := by
  let A := F.zeroReads C hc j
  have h : (adjoint C hc).ρ ∈ A :=
    Algebra.subset_adjoin (show (adjoint C hc).ρ ∈ F.coefficients C hc j from Or.inl rfl)
  exact A.smul_mem (A.add_mem A.one_mem h) _

include hf hd hn

/-- Exact cost in the explicitly stated background algebra. -/
theorem one_is_exact (j : I) (a : K) :
    (eraseAxis F j).proj (tr K N) ∉ F.zeroReads C hc j ∧
    F.oneUse C hc j (readWeight F C hc j a) ((eraseAxis F j).proj (tr K N)) := by
  let A := F.zeroReads C hc j
  obtain ⟨B⟩ := (F.nine_center C hc hf hd hn).2.2
  refine ⟨F.not_zero_reads C hc hf hd hn j,
    (48:K)⁻¹ • (B.average * lineMask (F.E j) (F.ν j)),
      A.smul_mem (A.mul_mem (F.average_mem C hc j B) (F.line_mem C hc j)) _,
    (4-2*a) • (adjoint C hc).mask, A.smul_mem (F.mask_mem C hc j) _,?_⟩
  rw [smul_mul_assoc]
  exact (one_read F C hc (fun i => (adjoint_fixed C hc _).mp (hf i)) hn hd j a B).symm

end Family

end
end KSFinal
