import KSFullAffine

namespace KSLocal.Reflection
open KSKoszul

variable {T I R S : Type*} [AddCommGroup T] [Fintype I] [DecidableEq I]
  [CommRing R] [CommRing S] [Nontrivial S] {f g : R × R}

variable (L : Reflection T I R) (v : KSLocal.Chart T) (P : Support f g S)

include P in
theorem viaOutside (i j : Bool) (h : v.meets (which i j)) (k : I) :
    ¬combined f g (L.via v false i j) := by
  rw [←allBoundaries]
  have a : P.π f.1 = 0 ∧ P.π f.2 = 0 := by
    rw [P.kernel,P.kernel]
    exact ⟨⟨1,0,0,0,by simp⟩,⟨0,1,0,0,by simp⟩⟩
  have b : P.π g.1 = 0 ∧ P.π g.2 = 0 := by
    rw [P.kernel,P.kernel]
    exact ⟨⟨0,0,1,0,by simp⟩,⟨0,0,0,1,by simp⟩⟩
  exact L.nonzero v P.π _ _ a b k false _ _ h

include P in
theorem startOutside (p : Bool) (k : I) :
    ¬combined f g (L.source v p false) := by
  rw [L.sourceFormula]
  intro h
  let t := if p then v.a else v.w
  have z : combined f g (L.θ t) := by
    apply (combinedMatrix _).mpr
    intro i j
    have c := (combinedPi _).mp ((combinedPi _).mp ((combinedPi _).mp
      ((combinedPi _).mp h k) i) k) j
    simpa [outer,t] using c
  have u := combinedMap (LinearMap.mulRight R (L.θ (-t))) z
  rw [LinearMap.mulRight_apply,L.coherence,←P.matrixZero,P.matrixOne] at u
  simpa using congrArg (fun B : PairBox I S => B k k) u

include P in
theorem endOutside (p : Bool) (k : I) :
    ¬combined f g (L.target v p false) := by
  let F : FourBox I R := fun a b c d => if a=k ∧ b=k ∧ c=k ∧ d=k then 1 else 0
  intro h
  have z := (P.kernel _).mpr (combinedApplied h F)
  rw [L.targetFormula] at z
  change P.π (∑ i, ∑ j, F i j j i) = 0 at z
  simp [F,ite_and] at z

noncomputable section
variable {K : Type*} [Field K] (U : Type*) [Nonempty U]
  (B : Reflection T I (Local K))

/-- Eight two-arrow identities in a genuine repeated Čech–Koszul
complex of the affine eight-coordinate model. The Čech overlap labels
and the normal-ideal perturbations of each lift are unrestricted. -/
theorem allEight (k : I) (s t : T) :
  (∀ i j : Bool,
    let w := (KSLocal.Chart.transverse (which i j)).symm ⟨0,0,s,t⟩
    realizes U ((Domain.poly K).mixed I) (B.via w false i j) (B.via w true i j)) ∧
  (∀ p : Bool,
    let w := (KSLocal.Chart.transverse 4).symm ⟨0,0,s,t⟩
    realizes U ((Domain.poly K).source I) (B.source w p false) (B.source w p true)) ∧
  (∀ p : Bool,
    let w := (KSLocal.Chart.transverse 5).symm ⟨0,0,s,t⟩
    realizes U ((Domain.poly K).target I) (B.target w p false) (B.target w p true)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j w
    have h := (KSLocal.Chart.transverseCoordinates (which i j) s t).1
    exact repeatedPair _ _ _ _ (B.agree w i j h) (B.viaOutside w (polynomialSupport K) i j h k)
  · intro p w
    have h := (KSLocal.Chart.transverseCoordinates 4 s t).1
    exact repeatedPair _ _ _ _ (B.sourceEq w p h) (B.startOutside w (polynomialSupport K) p k)
  · intro p w
    have h := (KSLocal.Chart.transverseCoordinates 5 s t).1
    exact repeatedPair _ _ _ _ (B.targetEq w p h) (B.endOutside w (polynomialSupport K) p k)

end
end KSLocal.Reflection
