import KSFullGeometricLocusActive

namespace KSGeometricLocus
open CategoryTheory HomologicalComplex
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSCocycleRows (Row)
open KSFixedSide (readLeft)
open KSAnchor (sees)
open KSBoxMap (functor)
open KSValuation (atLift)
open KSScanRow (total changeFirst)
open KSLiveScan (wrapped)
open DerivedCategory
open scoped KSSite KSOctet KSProbe KSSlit KSRealStalk KSBoxBlock
variable {k l : Fin 6} {p q : V} {A B : Row} {i j : ℤ}

open KSFlex (Local)
open KSOctet (space)

abbrev atStalk {R : Type} [CommRing R] {z : space} (φ : R →+* Local z) :=
  (KSSlit.atLift φ).mapHomologicalComplex (.up ℤ)

theorem exactIff {R S : Type} [CommRing R] [CommRing S] {z : space}
    (φ : R →+* Local z) (ψ : S →+* Local z) (X : KSRectangular.Total) (n : ℤ) :
    ((atStalk φ).obj X).ExactAt n ↔ ((atStalk ψ).obj X).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff' _ (n-1) n (n+1) (by simp) (by simp),
    HomologicalComplex.exactAt_iff' _ (n-1) n (n+1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff,ShortComplex.moduleCat_exact_iff]
  rfl

theorem retains (a : sees k p A i) (b : sees l q B j) :
    ¬∀ n, ((atStalk (RingHom.id (KSBoxAt.coeff k l p q))).obj
      (total functor A B)).ExactAt n := by
  intro e
  apply active a b
  intro n
  exact (exactIff (RingHom.id (KSBoxAt.coeff k l p q))
    (KSRealStalk.first k l p q) _ n).mp (e n)

end
end KSGeometricLocus