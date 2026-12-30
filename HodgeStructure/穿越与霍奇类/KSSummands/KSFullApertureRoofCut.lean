import KSFullApertureComponents

namespace KSAperture
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open scoped KSRealStalk KSOctet KSSlit
open HomologicalComplex DerivedCategory
variable (U : Domain) {A B P : CochainComplex Sheaves ℤ}

abbrev cut (X : CochainComplex Sheaves ℤ) :=
  ((operation U).mapHomologicalComplex (.up ℤ)).obj X

def inclusion (X : CochainComplex Sheaves ℤ) : cut U X ⟶ X where
  f i := incl U (X.X i)
  comm' i j _ := intertwine U (X.X i) (X.d i j)

theorem unchanged (X : CochainComplex Sheaves ℤ) {p : space} (h : p ∈ U) :
    IsIso ((mapped p).map (inclusion U X)) := by
  let : ∀ i, IsIso (((mapped p).map (inclusion U X)).f i) :=
    fun i => inside U (X.X i) h
  exact Hom.isIso_of_components _

def within (X : CochainComplex Sheaves ℤ) :=
  ∀ p, p ∉ U → ∀ i, IsZero ((atLift p).obj (X.X i))

def avoiding (X : CochainComplex Sheaves ℤ) :=
  ∀ p, p ∈ U → ∀ i, IsZero ((atLift p).obj (X.X i))

theorem insideCut (X : CochainComplex Sheaves ℤ) : within U (cut U X) := by
  intro p e i
  exact outside U (X.X i) e

end
end KSAperture