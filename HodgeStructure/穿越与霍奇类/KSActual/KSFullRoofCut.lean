import KSFullExtZeroComponents

namespace KSRoof
open CategoryTheory CategoryTheory.Limits KSSite KSProjection KSExtZero
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSValuation (atLift)
open KSConductor (mapped)
open HomologicalComplex DerivedCategory
open scoped KSProbe
variable (k : Fin 6) (U : Domain) {A B P : CochainComplex Sheaves ℤ}

abbrev cut (X : CochainComplex Sheaves ℤ) :=
  ((operation k U).mapHomologicalComplex (.up ℤ)).obj X

def inclusion (X : CochainComplex Sheaves ℤ) : cut k U X ⟶ X where
  f i := incl k U (X.X i)
  comm' i j _ := intertwine k U (X.X i) (X.d i j)

theorem unchanged (X : CochainComplex Sheaves ℤ) {p : V} (h : planeMap k p ∈ U) :
    IsIso ((mapped k p).map (inclusion k U X)) := by
  let : ∀ i, IsIso (((mapped k p).map (inclusion k U X)).f i) :=
    fun i => inside k U (X.X i) h
  exact Hom.isIso_of_components _

def within (X : CochainComplex Sheaves ℤ) :=
  ∀ p, planeMap k p ∉ U → ∀ i, IsZero ((atLift k p).obj (X.X i))

def avoiding (X : CochainComplex Sheaves ℤ) :=
  ∀ p, planeMap k p ∈ U → ∀ i, IsZero ((atLift k p).obj (X.X i))

theorem insideCut (X : CochainComplex Sheaves ℤ) : within k U (cut k U X) := by
  intro p e i
  exact outside k U (X.X i) e

end
end KSRoof