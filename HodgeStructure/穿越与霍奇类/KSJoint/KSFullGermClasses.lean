import KSFullGermRestriction

namespace KSGerm
open Filter Topology
open scoped ContDiff
noncomputable section

open KSKoszul KSLocal

variable {T J : Type*} [AddCommGroup T] [Fintype J] [DecidableEq J]
    (L : Reflection T J R) (v : KSLocal.Chart T) (k : J)

omit [DecidableEq J] in
theorem classes (A : Box (PairBox J R) →ₗ[R] Box (PairBox J R))
    (h : ∀ x, deriv f g A x = 0) :
    ∃ B : Box (PairBox J R) →ₗ[R] Box (PairBox J R), ∃ P : Module.End R (PairBox J R),
      ∀ x, A x = deriv f g B x + top P x :=
  allClasses (sequenceFree sequence _) A h

include k in
theorem crossing (i j : Bool) (h : v.meets (Reflection.which i j)) :
    L.via v false i j = L.via v true i j ∧
      ¬ combined f g (L.via v false i j) :=
  ⟨L.agree v i j h,L.viaOutside v support i j h k⟩

include k in
theorem fromSource (h : v.meets 4) (p : Bool) :
    L.source v p false = L.source v p true ∧ ¬combined f g (L.source v p false) :=
  ⟨L.sourceEq v p h,L.startOutside v support p k⟩

include k in
theorem atTarget (h : v.meets 5) (p : Bool) :
    L.target v p false = L.target v p true ∧ ¬combined f g (L.target v p false) :=
  ⟨L.targetEq v p h,L.endOutside v support p k⟩

include k in
theorem startPair (h : v.meets 4) (p i : Bool) :
    ¬ nullOne R (product f g) (D (if i then g else f)) (L.startLeg v i) ∧
    ¬ nullOne R (D (if i then g else f)) (fun _ => 0)
        (fun x => L.enter v p i (x 0)) :=
  L.legsBefore v support h k p i

include k in
theorem endPair (h : v.meets 5) (p i : Bool) :
    ¬ nullOne R (fun _ => 0) (D (if i then g else f))
       (fun x => bottom (L.leave v p i x)) ∧
    ¬ nullOne R (D (if i then g else f)) (product f g)
       (KSLocal.Reflection.endLeg (I:=J) (R:=R) i) :=
  L.legsAfter v support h k p i

end
end KSGerm