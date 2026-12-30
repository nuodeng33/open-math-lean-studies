import KSFullEntry

namespace KSLocal.Reflection
open KSKoszul

variable {T I R S : Type*} [AddCommGroup T] [Fintype I] [DecidableEq I]
  [CommRing R] [CommRing S] {f g : R × R}

variable (L : Reflection T I S) (v : KSLocal.Chart T) (P : Support f g S)

def restrictTensor (A : FourBox I R) : FourBox I S :=
  fun i j k l => P.π (A i j k l)

def mixedLift (i j p : Bool) (A : Module.End R (PairBox I R)) :=
   ∀ F, P.matrices (A F) = L.via v p i j (P.matrices F)

def sourceLift (p i : Bool) (A : FourBox I R) :=
   restrictTensor P A = L.source v p i

def targetLift (p j : Bool) (A : FourBox I R →ₗ[R] R) :=
   ∀ F, P.π (A F) = L.target v p j (restrictTensor P F)

theorem mixedEqual (i j : Bool) (v0 : v.meets (which i j)) {A B : Module.End R (PairBox I R)}
    (ha : L.mixedLift v P i j false A) (hb : L.mixedLift v P i j true B) :
    combined f g (A-B) := by
  apply (P.maps _ _).mpr
  intro F
  rw [ha F,hb F,L.agree v i j v0]

theorem mixedNonzero [Nontrivial S] (i j : Bool) (v0 : v.meets (which i j))
    (k : I) {A : Module.End R (PairBox I R)} (ha : L.mixedLift v P i j false A) :
    ¬ combined f g A := by
  intro h
  have z := (P.matrixZero _).mpr (combinedApplied h 1)
  rw [ha 1,P.matrixOne] at z
  exact L.unitVia v i j v0 k z

theorem sourceEqual (p : Bool) (v0 : v.meets 4) {A B : FourBox I R}
    (ha : L.sourceLift v P p false A) (hb : L.sourceLift v P p true B) :
    combined f g (A-B) := by
  have e : restrictTensor P A = restrictTensor P B := ha.trans ((L.sourceEq v p v0).trans hb.symm)
  exact (P.tensors _ _).mpr fun i j k l =>
    congrFun (congrFun (congrFun (congrFun e i) j) k) l

theorem sourceNonzero [Nontrivial S] (p : Bool) (k : I) {A : FourBox I R}
    (ha : L.sourceLift v P p false A) : ¬ combined f g A := by
  intro h
  have z : combined f g (A-0) := by simpa
  apply L.unitSource v p k
  rw [←show restrictTensor P A = L.source v p false from ha]
  funext i j l m
  exact ((P.tensors A 0).mp z i j l m).trans (map_zero _)

theorem targetEqual (p : Bool) (v0 : v.meets 5) {A B : FourBox I R →ₗ[R] R}
    (ha : L.targetLift v P p false A) (hb : L.targetLift v P p true B) :
    combined f g (A-B) := by
  apply (P.values _ _).mpr
  intro F
  rw [ha F,hb F,L.targetEq v p v0]

theorem targetNonzero [Nontrivial S] (p : Bool) (k : I)
    {A : FourBox I R →ₗ[R] R} (ha : L.targetLift v P p false A) : ¬ combined f g A := by
  let F : FourBox I R := fun a b c d => if a=k ∧ b=k ∧ c=k ∧ d=k then 1 else 0
  intro h
  have z := (P.kernel _).mpr (combinedApplied h F)
  rw [ha F,L.targetFormula] at z
  have e (i j : I) : P.π (F i j j i) = if i=k ∧ j=k then 1 else 0 := by
    by_cases a : i=k <;> by_cases b : j=k <;> simp [F,a,b]
  change ∑ i, ∑ j, P.π (F i j j i) = 0 at z
  simp [e,ite_and] at z

end KSLocal.Reflection
