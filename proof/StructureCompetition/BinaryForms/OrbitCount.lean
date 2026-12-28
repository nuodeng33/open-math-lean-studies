module

public import StructureCompetition.BinaryForms.ClassLabels

/-! A bijection from the actual quotient of critical forms by rotations, reflections and scaling to the finite label set. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]}

theorem orbit_label (hd : 3≤d) (hp : CriticalPoint d P) (hq : CriticalPoint d Q) :
    Related (traceForm d P) (traceForm d Q) ↔ label d P=label d Q := by
  refine ⟨label_invariant hp.2.1 hq.2.1,fun he => ?_⟩
  obtain ⟨k,z,_,h⟩ := hp.rep hd
  obtain ⟨n,r,_,g⟩ := hq.rep hd
  have hv := h.key.symm.trans (he.trans g.key)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv
  exact h.equivalent.trans g.equivalent.symm

abbrev CriticalForms (d : ℕ) := {P : ℝ[X] // CriticalPoint d P}

def byOrthogonal (d : ℕ) : Setoid (CriticalForms d) where
  r P Q := Related (traceForm d P.val) (traceForm d Q.val)
  iseqv := ⟨fun _ => Related.refl _,Related.symm,Related.trans⟩

def orbitLabel (hd : 3≤d) : CriticalForms d → ↥(labels d) :=
  fun P => ⟨label d P.val,by
    obtain ⟨k,z,hk,hp⟩ := P.property.rep hd
    rwa [hp.key]⟩

def orbitMap (hd : 3≤d) : Quotient (byOrthogonal d) → ↥(labels d) :=
  Quotient.lift (orbitLabel hd) (fun P Q h =>
    Subtype.ext ((orbit_label hd P.property Q.property).mp h))

theorem orbit_bijection (hd : 3≤d) : Function.Bijective (orbitMap hd) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y (motive := fun x y => orbitMap hd x=orbitMap hd y → x=y) ?_
    intro A B h
    exact Quotient.sound ((orbit_label hd A.property B.property).mpr (congrArg Subtype.val h))
  rintro ⟨⟨k,z⟩,h⟩
  obtain ⟨P,hp,hr⟩ := label_realized hd h
  exact ⟨Quotient.mk _ ⟨P,hp⟩,Subtype.ext hr.key⟩

theorem critical_orbits (hd : 3≤d) :
    Nat.card (Quotient (byOrthogonal d)) = if Even d then d+1 else (d+3)/2 := by
  rw [Nat.card_congr (Equiv.ofBijective _ (orbit_bijection hd)),Nat.card_eq_fintype_card,
    Fintype.card_coe,labels_card]

end
end StructureCompetition.BinaryForms
