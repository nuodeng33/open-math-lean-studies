import KSFullGermClasses

namespace KSGerm
open Filter Topology
open scoped ContDiff
noncomputable section

open KSKoszul KSLocal

variable {T J : Type*} [AddCommGroup T] [Fintype J] [DecidableEq J]
    (L : Reflection T J R) (U : Type*) [Nonempty U] (k : J)

include k in
theorem allEight (s t : T) :
  (∀ i j : Bool,
    let w := (KSLocal.Chart.transverse (Reflection.which i j)).symm ⟨0,0,s,t⟩
    realizes U (domain.mixed J) (L.via w false i j) (L.via w true i j)) ∧
  (∀ p : Bool,
    let w := (KSLocal.Chart.transverse 4).symm ⟨0,0,s,t⟩
    realizes U (domain.source J) (L.source w p false) (L.source w p true)) ∧
  (∀ p : Bool,
    let w := (KSLocal.Chart.transverse 5).symm ⟨0,0,s,t⟩
    realizes U (domain.target J) (L.target w p false) (L.target w p true)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j w
    have h := (KSLocal.Chart.transverseCoordinates (Reflection.which i j) s t).1
    obtain ⟨a,b⟩ := crossing L w k i j h
    exact repeatedPair _ _ _ _ a b
  · intro p w
    have h := (KSLocal.Chart.transverseCoordinates 4 s t).1
    obtain ⟨a,b⟩ := fromSource L w k h p
    exact repeatedPair _ _ _ _ a b
  intro p w
  have h := (KSLocal.Chart.transverseCoordinates 5 s t).1
  obtain ⟨a,b⟩ := atTarget L w k h p
  exact repeatedPair _ _ _ _ a b

include k in
theorem allLegs (s t : T) (p i : Bool) :
    let v := (KSLocal.Chart.transverse 4).symm ⟨0,0,s,t⟩
    let u := (KSLocal.Chart.transverse 5).symm ⟨0,0,s,t⟩
    let z := if i then g else f
    (¬ nullOne R (product f g) (D z) (L.startLeg v i) ∧
     ¬ nullOne R (D z) (fun _ => 0) (fun x => L.enter v p i (x 0))) ∧
    (¬ nullOne R (fun _ => 0) (D z) (fun x => bottom (L.leave u p i x)) ∧
     ¬ nullOne R (D z) (product f g) (KSLocal.Reflection.endLeg (I:=J) (R:=R) i)) :=
  ⟨startPair L _ k (KSLocal.Chart.transverseCoordinates 4 s t).1 p i,
   endPair L _ k (KSLocal.Chart.transverseCoordinates 5 s t).1 p i⟩

end
end KSGerm