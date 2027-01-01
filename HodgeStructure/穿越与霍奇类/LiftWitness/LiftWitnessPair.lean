import LiftWitnessReduce

namespace LiftWitness

variable {A V R D : Type*} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup R] [AddCommGroup D] (d : Diagram A V R D)

def residual : R →+ R := AddMonoidHom.id R - d.place.comp d.probe

theorem residual_apply (r : R) :
    residual d r = r-d.place (d.probe r) := rfl

theorem residual_ker (r : R) : d.probe (residual d r) = 0 := by
  rw [residual_apply, map_sub, d.retract, sub_self]

theorem residual_eq (r r' : R) (h : d.forget r = d.forget r') :
    residual d r = residual d r' := by
  obtain ⟨x,hx⟩ := (ambiguity d r r').mp h
  rw [← sub_eq_zero, ← map_sub, ← hx, residual_apply, d.retract, sub_self]

abbrev Parts := Defect d × d.probe.ker

def parts : R →+ Parts d where
  toFun r := (QuotientAddGroup.mk' d.ch.range (d.probe r), ⟨residual d r, residual_ker d r⟩)
  map_zero' := by
    apply Prod.ext
    · exact (d.probe.map_zero ▸ (QuotientAddGroup.mk' d.ch.range).map_zero)
    · exact Subtype.ext (map_zero (residual d))
  map_add' r s := by
    apply Prod.ext
    · change QuotientAddGroup.mk' d.ch.range (d.probe (r+s)) = _ + _
      rw [map_add,map_add]
    · exact Subtype.ext (map_add (residual d) r s)

theorem fibre (r s : R) (h : d.forget r = d.forget s) :
    parts d r = parts d s :=
  Prod.ext (ambiguity_mod d _ _ h) (Subtype.ext (residual_eq d _ _ h))

end LiftWitness
