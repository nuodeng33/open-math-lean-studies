import LiftWitnessPeriod

namespace LiftWitness

variable {A V R D : Type*} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup R] [AddCommGroup D] (d : Diagram A V R D)

noncomputable def rest : D →+ R :=
  (d.probe.ker.subtype.comp (AddMonoidHom.snd _ _)).comp (combine d).symm.toAddMonoidHom

theorem rest_forget (r : R) : rest d (d.forget r) = residual d r := by
  change ((read d (d.forget r)).2 : R) = _
  rw [read_forget]
  rfl

theorem rest_iff (z : D) : rest d z = 0 ↔ ∃ b, emit d b = z := by
  constructor
  · obtain ⟨r,rfl⟩ := d.onto z
    rw [rest_forget,residual_apply,sub_eq_zero]
    intro he
    exact ⟨d.probe r,congrArg d.forget he.symm⟩
  · rintro ⟨b,rfl⟩
    change rest d (d.forget (d.place b)) = _
    rw [rest_forget,residual_apply,d.retract,sub_self]

structure PowerLaw {A V R D : Type*} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup R] [AddCommGroup D] (d : Diagram A V R D) where
  T : R →+ R
  f : D →+ D
  free : ∀ v : R, ∀ l : ℕ, 0 < l → l • v = 0 → v = 0
  commute : ∀ r, f (d.forget r) = d.forget (T r)
  bottom : ∀ b, T (d.place b) = (2:ℕ) • d.place b
  lead : ∀ r, d.probe (T r) = (2:ℕ) • d.probe r
  drop : ∀ r, d.probe r = 0 → ∃ l, Tail T l r

variable (p : PowerLaw d)

theorem rest_step (z : D) : rest d (p.f z) = p.T (rest d z) := by
  obtain ⟨r,rfl⟩ := d.onto z
  rw [p.commute,rest_forget,rest_forget,residual_apply,residual_apply,
      p.lead,map_nsmul,map_sub,p.bottom]

theorem step_emit (b : V) : p.f (emit d b) = (2:ℕ) • emit d b := by
  change p.f (d.forget (d.place b)) = _
  rw [p.commute,p.bottom,map_nsmul]
  rfl

end LiftWitness
