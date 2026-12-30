import KSFinalBivector

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

namespace Frame
variable (B : Frame Q n)

open Forms
variable (v : Module.Basis J K (even Q)) [Invertible (2:K)]
    (C : (Square K J)ˣ) (hc : C.val.transpose = -C.val) (h : even Q)
    (he : C.val = LinearMap.BilinForm.toMatrix v (pairing h))
include he


omit [Invertible (2:K)] in
theorem right_dual (s t : even Q) (hst : h.val * reverse s.val = t.val * h.val) :
    (adjoint C hc).ρ (rightMatrix v s) = rightMatrix v t := by
  have hr := right_transpose v h s t hst
  rw [← he] at hr
  rw [adjoint_val,mul_assoc,hr,Units.inv_mul_cancel_left]

/-- Construct a companion from two Clifford elements on the right. -/
theorem right_companion (flip neg : Bool) (s t : even Q) (hs : IsUnit s.val) (ht : IsUnit t.val)
    (hsu : s.val * ι Q (B.b 0) =
      if flip then -(ι Q (B.b 0) * s.val) else ι Q (B.b 0) * s.val)
    (htu : t.val * ι Q (B.b 0) = ι Q (B.b 0) * t.val)
    (hsr : h.val * reverse s.val =
      if neg then -(s.val*h.val) else s.val*h.val)
    (hst : s.val * t.val = -(t.val*s.val)) :
    Nonempty (Family.Companion (B.matrices v (B.b 0) (B.norm 0)) (adjoint C hc) flip neg) := by
  refine ⟨⟨rightMatrix v s, right_unit v s hs, ?_, ?_, rightMatrix v t,
    right_unit v t ht, ?_, right_anti v s t hst⟩⟩
  · intro i
    let F := B.matrices v (B.b 0) (B.norm 0)
    apply (F.isUnit i).mul_right_cancel
    rw [Family.shift]
    cases flip
    · exact right_commute v _ _ hsu (B.b i)
    · rw [ite_eq_left rfl,neg_mul]
      exact right_anticommute v _ _ hsu (B.b i)
  · cases neg
    · exact right_dual v C hc h he s s hsr
    · have ht' : h.val * reverse s.val = (-s).val * h.val := by
        rw [Subalgebra.coe_neg,neg_mul]
        exact hsr
      rw [right_dual v C hc h he s (-s) ht',right_neg,ite_eq_left rfl]
  · intro i
    exact right_commute v _ _ htu (B.b i)

end Frame
end
end KSFinal
