import KSFullUniformLocus

namespace KSUniform
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V I goodAt)
variable {J : Type}

open KSSeed (Period displacement)
open KSDeck (Γ)
open KSPlane (reset Lift)
open KSSingle (coords mark)
open KSUnary (first second)

theorem physical (b : Bool) (m : Γ) (x : V) :
    coords b (reset m x) = coords b x - displacement (mark b (m,0)) := by
  rw [reset,KSCob.shiftValue]
  have e : mark b (-m,0) = -mark b (m,0) := by cases b <;> rfl
  rw [e]
  change _ + KSDeck.holonomy (-_) = _ - KSDeck.holonomy _
  rw [map_neg,sub_eq_add_neg]

theorem isJoint (p : V) (m : Γ) :
    m ∈ both p ↔ KSDeck.plane (reset m p) := by
  have f : KSReframe.normal false (reset m p) ↔ m.1 ∈ labels p false := by
    rw [KSCob.normal,physical,sub_eq_zero]
    rfl
  have g : KSReframe.normal true (reset m p) ↔ m.2 ∈ labels p true := by
    rw [KSCob.normal,physical,sub_eq_zero]
    rfl
  rw [pairing,←f,←g,KSUnary.locus,KSUnary.locus]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.1,h.1.2⟩,fun h => ⟨⟨h.2.2.1,h.2.2.2⟩,h.1,h.2.1⟩⟩

theorem joint (p : V) (k : Fin 6) :
    (both p).Nonempty ↔ KSDeck.planeMap k p ∈ KSDeck.surface k := by
  rw [KSPlane.one]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,(isJoint _ _).mp h,fun _ y => atMostOne _ ((isJoint _ _).mpr y) h⟩
  rintro ⟨m,h,_⟩
  exact ⟨m,(isJoint _ _).mpr h⟩

theorem value (p : V) (b : Bool) (v : J → Period) (m : J) (z : V) :
    (translate p (first b) (fun j => (v j).1) z m,
      translate p (second b) (fun j => (v j).2) z m) =
      coords b (z+p) - displacement (v m) := rfl

theorem singleActual (p : V) (b : Bool) (m : Period) (z : V) :
    (translate p (first b) Prod.fst z m,translate p (second b) Prod.snd z m) =
      coords b (KSSheet.clear b m (z+p)) :=
  (KSSheet.actualCoords b m (z+p)).symm

theorem jointActual (p : V) (b : Bool) (m : Γ) (z : V) :
    let v := fun j : Γ => mark b (j,0)
    (translate p (first b) (fun j => (v j).1) z m,
      translate p (second b) (fun j => (v j).2) z m) =
      ((Lift.axis m (first b)).val (z+p),(Lift.axis m (second b)).val (z+p)) :=
  (physical b m (z+p)).symm

end
end KSUniform