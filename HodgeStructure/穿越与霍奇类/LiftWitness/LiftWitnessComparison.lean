import LiftWitnessNoBoundary

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

variable {K C : Type*} [AddCommGroup K] (p : Input H K C)

variable {A R D : Type*} [AddCommGroup A] [AddCommGroup R] [AddCommGroup D]
   (d : Diagram A (H 0) R D)

variable (cover : ∀ v, v ∈ p.allowed ↔ ∃ a, d.ch a = v)

include cover in
theorem weak_zero (b : H 0) :
    emit d b = 0 ↔ b ∈ p.allowed := (emit_iff d b).trans (cover b).symm

include cover in
theorem simultaneous (x : Table H) :
    (∃ z, p.restrict z = x) ↔ ∀ i, emit d (x.val (i+2) 0 (i+1)) = 0 := by
  simp only [← support,detect,weak_zero p d cover]

include cover in
theorem trace_collapse (x y : Table H) :
    (∃ z, p.restrict z = x-y) ↔ ∀ i, emit d (limits.symm x i) =
                                         emit d (limits.symm y i) := by
  rw [← subtract,same_read]
  apply forall_congr'
  intro i
  rw [← sub_eq_zero,← map_sub,weak_zero p d cover]
  rfl

include cover in
theorem each_coeff (b : H 0) :
    (∃ z, p.restrict z = limits (fun _ => b)) ↔ emit d b = 0 := by
  rw [simultaneous p d cover]
  constructor
  · intro h
    have h0 := h 0
    rw [← coeff_formula,AddEquiv.symm_apply_apply] at h0
    exact h0
  · intro he i
    rw [← coeff_formula,AddEquiv.symm_apply_apply]
    exact he

end LiftWitness
