import LiftWitnessRemainder

namespace LiftWitness

variable {A V R D : Type*} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup R] [AddCommGroup D] (d : Diagram A V R D)

variable {P G : Type*} [AddCommGroup P] [AddCommGroup G]
  (link : P →+ R) (trace : D →+ G)
  (seq : ∀ r, trace (d.forget r) = 0 ↔ ∃ y, link y = r)
  (inc : ∀ y, ∃ b, d.place b = link y)
  (hit : ∀ b, ∃ y, link y = d.place b)

include seq inc hit in
theorem total (z : D) :
    trace z = 0 ↔ ∃ b, emit d b = z := by
  constructor
  · obtain ⟨r,rfl⟩ := d.onto z
    intro h
    obtain ⟨y,rfl⟩ := (seq r).mp h
    obtain ⟨b,hb⟩ := inc y
    exact ⟨b,congrArg d.forget hb⟩
  · rintro ⟨b,rfl⟩
    exact (seq _).mpr (hit b)

include seq hit in
noncomputable def embed : Defect d →+ trace.ker :=
  (reduce d).codRestrict trace.ker (fun b => by
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective d.ch.range b
    exact (seq _).mpr (hit v))

include seq hit in
theorem embed_mk (v : V) :
    (embed d link trace seq hit (QuotientAddGroup.mk' d.ch.range v) : D) =
      emit d v := rfl

include seq inc hit in
theorem bijective :
    Function.Bijective (embed d link trace seq hit) := by
  constructor
  · intro b c e
    exact reduce_inj d (congrArg (fun x : trace.ker => (x : D)) e)
  · rintro ⟨z,hz⟩
    obtain ⟨v,hv⟩ := (total d link trace seq inc hit z).mp hz
    exact ⟨QuotientAddGroup.mk' d.ch.range v,Subtype.ext hv⟩

end LiftWitness
