import KSFullGeometricLocusIdentity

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

theorem faithful (a : sees k p A i) :
    Q.map ((KSConductor.mapped k p).map (𝟙 A))≠0 := by
  rw [CategoryTheory.Functor.map_id]
  obtain ⟨r⟩ := a
  exact fun t => KSAnchor.nonzero r ((test _).mp t i)

theorem classOf (a : sees k p A i) (b : sees l q B j) :
    (wrapped (readLeft k p l q)).map (𝟙 (total functor A B))≠0 := by
  obtain ⟨u⟩ := KSAnchor.toZero b
  have e := KSLiveScan.transfer functor B (atLift k p) (readLeft k p l q)
    (𝟙 A) j (KSActiveTest.liveLeft k p u) (faithful a)
  have t : changeFirst functor B (𝟙 A)=𝟙 (total functor A B) :=
    KSVanish.idMap _ _ _
  rwa [t] at e

theorem active (a : sees k p A i) (b : sees l q B j) :
    ¬∀ n, (((readLeft k p l q).mapHomologicalComplex (.up ℤ)).obj
      (total functor A B)).ExactAt n := by
  intro h
  apply classOf a b
  apply KSLiveScan.upward
  rw [CategoryTheory.Functor.map_id]
  exact (test _).mpr h

end
end KSGeometricLocus