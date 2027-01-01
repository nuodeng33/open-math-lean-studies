import LiftWitnessData

namespace LiftWitness

variable {A V R D : Type*} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup R] [AddCommGroup D] (d : Diagram A V R D)

abbrev Defect := V ⧸ d.ch.range

noncomputable def reduce : Defect d →+ D :=
  QuotientAddGroup.lift d.ch.range (emit d) (by
    rintro _ ⟨a,rfl⟩
    exact (emit_iff d _).mpr ⟨a,rfl⟩)

theorem reduce_mk (b : V) :
    reduce d (QuotientAddGroup.mk' d.ch.range b) = emit d b := rfl

theorem reduce_inj : Function.Injective (reduce d) := by
  intro b b' h
  have h' : reduce d (b-b') = 0 := by rw [map_sub, h, sub_self]
  suffices b-b'=0 from sub_eq_zero.mp this
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective d.ch.range (b-b')
  rw [← hx, reduce_mk, emit_iff] at h'
  rw [← hx]
  exact (QuotientAddGroup.eq_zero_iff _).mpr h'

theorem ambiguity_mod (u v : R) (h : d.forget u = d.forget v) :
    QuotientAddGroup.mk' d.ch.range (d.probe u) =
    QuotientAddGroup.mk' d.ch.range (d.probe v) := by
  obtain ⟨x,hx⟩ := (ambiguity d u v).mp h
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hx, d.retract]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩

end LiftWitness
