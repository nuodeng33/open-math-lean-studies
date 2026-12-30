import KSFullNull

namespace KSLocal.Reflection
open KSKoszul
variable {T I R S : Type*} [AddCommGroup T] [Fintype I] [DecidableEq I]
  [CommRing R] [CommRing S] [Nontrivial S] {f g : R × R}

variable (L : Reflection T I R) (v : KSLocal.Chart T) (P : Support f g S)

include P in
theorem legsBefore (h : v.meets 4) (k : I) (p i : Bool) :
    ¬ nullOne R (product f g) (D (if i then g else f)) (L.startLeg v i) ∧
    ¬ nullOne R (D (if i then g else f)) (fun _ => 0)
       (fun x => L.enter v p i (x 0)) := by
  have nz : ¬combined f g (L.source v p i) := by
    cases i
    · exact L.startOutside v P p k
    · rw [←L.sourceEq v p h]
      exact L.startOutside v P p k
  let x := deltaAt R 0 0
  have e : L.enter v p i (L.startLeg v i x 0) = L.source v p i := by
    rw [←L.startComposition,sourceLast,show x 0 0 = 1 by simp [x,deltaAt],one_smul]
  constructor
  · intro u
    have z := nullCombined _ _ _ (complexFlat f g) (flat f g i) u x
    have r := combinedMap (L.enter v p i) ((combinedPi _).mp z 0)
    exact nz (e ▸ r)
  intro u
  have z := nullCombined _ _ _ (flat f g i) (fun _ => combinedZero _ _) u (L.startLeg v i x)
  exact nz (e ▸ z)

include P in
theorem legsAfter (h : v.meets 5) (k : I) (p j : Bool) :
    ¬ nullOne R (fun _ => 0) (D (if j then g else f))
       (fun x => bottom (L.leave v p j x)) ∧
    ¬ nullOne R (D (if j then g else f)) (product f g)
       (endLeg (I:=I) (R:=R) j) := by
  have nz : ¬combined f g (L.target v p j) := by
    cases j
    · exact L.endOutside v P p k
    · rw [←L.targetEq v p h]
      exact L.endOutside v P p k
  rw [combinedFree] at nz
  constructor
  · intro u
    apply nz
    intro x
    have z := nullCombined _ _ _ (fun _ => combinedZero _ _) (flat f g j) u x
    exact combinedMap evaluation ((combinedPi _).mp z 3)
  intro u
  apply nz
  intro x
  have z := nullCombined _ _ _ (flat f g j) (complexFlat f g) u (bottom (L.leave v p j x))
  rw [←L.endComposition,targetLast] at z
  exact (combinedPi _).mp ((combinedPi _).mp z 3) 3

noncomputable section
variable {K : Type*} [Field K] (B : Reflection T I (Local K))

theorem affineLegs (s t : T) (k : I) (p i : Bool) :
    let v := (KSLocal.Chart.transverse 4).symm ⟨0,0,s,t⟩
    let u := (KSLocal.Chart.transverse 5).symm ⟨0,0,s,t⟩
    let z := if i then g₀ K else f₀ K
    (¬ nullOne (Local K) (product (f₀ K) (g₀ K)) (D z) (B.startLeg v i) ∧
     ¬ nullOne (Local K) (D z) (fun _ => 0) (fun x => B.enter v p i (x 0))) ∧
    (¬ nullOne (Local K) (fun _ => 0) (D z) (fun x => bottom (B.leave u p i x)) ∧
     ¬ nullOne (Local K) (D z) (product (f₀ K) (g₀ K)) (endLeg (I:=I) (R:=Local K) i)) :=
  ⟨B.legsBefore _ (polynomialSupport K) (KSLocal.Chart.transverseCoordinates 4 s t).1 k p i,
   B.legsAfter _ (polynomialSupport K) (KSLocal.Chart.transverseCoordinates 5 s t).1 k p i⟩

end
end KSLocal.Reflection
