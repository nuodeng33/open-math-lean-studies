import LiftWitnessPair

namespace LiftWitness

variable {A V R D : Type*} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup R] [AddCommGroup D] (d : Diagram A V R D)

noncomputable def read (z : D) : Parts d := parts d (d.onto z).choose

theorem read_forget (r : R) : read d (d.forget r) = parts d r :=
  fibre d _ _ (d.onto (d.forget r)).choose_spec

noncomputable def restore : Parts d →+ D :=
  (reduce d).comp (AddMonoidHom.fst _ _) +
    (d.forget.comp d.probe.ker.subtype).comp (AddMonoidHom.snd _ _)

theorem restore_pair (b : Defect d) (r : d.probe.ker) :
    restore d (b,r) = reduce d b + d.forget r := rfl

theorem restore_parts (r : R) : restore d (parts d r) = d.forget r := by
  change emit d (d.probe r) + d.forget (r - d.place (d.probe r)) = _
  rw [map_sub]
  exact add_sub_cancel _ _

theorem restore_read (z : D) : restore d (read d z) = z := by
  obtain ⟨r,rfl⟩ := d.onto z
  rw [read_forget, restore_parts]

theorem read_restore (z : Parts d) : read d (restore d z) = z := by
  obtain ⟨b,r,hr⟩ := z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective d.ch.range b
  change d.probe r = 0 at hr
  change read d (d.forget (d.place x) + d.forget r) = _
  rw [← map_add, read_forget]
  apply Prod.ext
  · change QuotientAddGroup.mk' d.ch.range (d.probe (d.place x+r)) = _
    rw [map_add, d.retract, hr, add_zero]
  · apply Subtype.ext
    change residual d (d.place x+r) = r
    rw [residual_apply, map_add, d.retract, hr, add_zero, add_sub_cancel_left]

end LiftWitness
