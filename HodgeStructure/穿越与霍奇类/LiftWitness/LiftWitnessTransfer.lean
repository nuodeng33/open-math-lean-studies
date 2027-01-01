import LiftWitnessSplit

namespace LiftWitness

variable {A V R D : Type*} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup R] [AddCommGroup D] (d : Diagram A V R D)

noncomputable def combine : Parts d ≃+ D where
  toFun := restore d
  invFun := read d
  left_inv := read_restore d
  right_inv := restore_read d
  map_add' := map_add (restore d)

theorem split (b : V) :
    (combine d).symm (emit d b) = (QuotientAddGroup.mk' d.ch.range b, 0) := by
  change read d (d.forget (d.place b)) = _
  rw [read_forget]
  apply Prod.ext
  · change QuotientAddGroup.mk' d.ch.range (d.probe (d.place b)) = _
    rw [d.retract]
  · apply Subtype.ext
    change residual d (d.place b) = 0
    rw [residual_apply,d.retract,sub_self]

def FiniteOrder {G : Type*} [AddCommGroup G] (g : G) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n • g = 0

theorem killed (b : V) (n : ℕ) :
    n • emit d b = 0 ↔ ∃ x, d.ch x = n • b := by
  rw [← map_nsmul,emit_iff]

theorem torsion (b : V) :
    FiniteOrder (emit d b) ↔ ∃ n : ℕ, 0 < n ∧ ∃ x, d.ch x = n • b := by
  simp only [FiniteOrder,killed]

end LiftWitness
