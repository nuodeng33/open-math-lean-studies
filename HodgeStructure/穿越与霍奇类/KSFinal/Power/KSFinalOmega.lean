import KSFinalForm

namespace KSFinal
noncomputable section

variable {K I N : Type*} [Field K] [Fintype N] [DecidableEq N]

namespace Forms

variable [Fintype I] (F : Family K I (Square K N))
    (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

def packet : Fourth K N :=
  ∑ i, (F.ν i)⁻¹ • halfWedge (C.val * F.E i)

theorem packet_contract (Y : Square K N) :
    contraction (packet F C) Y =
      ∑ i, (F.ν i)⁻¹ • contraction (halfWedge (C.val * F.E i)) Y := by
  ext a b
  simp only [packet, contraction, LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    Finset.sum_apply,Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply,Finset.sum_mul,
    smul_mul_assoc,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

variable [Invertible (2:K)]

/-- An operator determined by the skew form and a single four-form. It
    discards the anti-self-adjoint part before contracting the two middle slots. -/
def measure (Ω : Fourth K N) : Module.End K (Square K N) :=
  -(LinearMap.mulLeft K (C⁻¹).val).comp
    ((contraction Ω).comp ((LinearMap.mulRight K (C⁻¹).val).comp (adjoint C hc).mask))

theorem measure_val (Ω : Fourth K N) (x : Square K N) :
    measure C hc Ω x =
      -((C⁻¹).val * contraction Ω ((adjoint C hc).mask x * (C⁻¹).val)) := rfl

def tr (K N : Type*) [Field K] [Fintype N] : Square K N →ₗ[K] K :=
  Matrix.traceLinearMap N K K

variable (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
include hf

theorem observe_packet (h1 : tr K N 1 ≠ 0) :
    measure C hc (packet F C) = F.response (tr K N) * (adjoint C hc).mask := by
  apply LinearMap.ext
  intro x
  let y := (adjoint C hc).mask x
  change measure C hc (packet F C) x = F.response (tr K N) y
  rw [measure_val,packet_contract,Finset.mul_sum,← Finset.sum_neg_distrib,
    F.response_raw _ h1,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm,← smul_neg,
    contracted_axis C hc (F.E i) y ((adjoint_fixed C hc _).mpr (hf i))
      ((adjoint C hc).mask_image x),smul_sub,smul_smul,smul_comm _ (2:K)]
  rfl

variable [DecidableEq I] [CharZero K]

/-- Recovery in every algebra of operators closed under linear combinations
    and composition. No assumption that the Clifford letters are themselves
    accessible. -/
theorem recover (hn : 4 < Fintype.card N)
    (R : Subalgebra K (Module.End K (Square K N))) (hm : (adjoint C hc).mask ∈ R)
    (ho : measure C hc (packet F C) ∈ R) :
    F.proj (tr K N) ∈ R := by
  have h1 : tr K N 1 = (Fintype.card N:K) := Matrix.trace_one
  have hne : tr K N 1 ≠ 0 := by rw [h1]; exact Nat.cast_ne_zero.mpr (by omega)
  rw [observe_packet F C hc hf hne] at ho
  exact F.single_recovery (tr K N) (adjoint C hc)
    (fun i => (adjoint_fixed C hc _).mpr (hf i)) Matrix.trace_mul_comm
    (adjoint_trace C hc) (Fintype.card N) hn h1 R hm ho

theorem generated (hn : 4 < Fintype.card N) :
    F.proj (tr K N) ∈ Algebra.adjoin K
      ({(adjoint C hc).mask,measure C hc (packet F C)} : Set (Module.End K (Square K N))) :=
  recover F C hc hf hn _ (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))

end Forms
end
end KSFinal
