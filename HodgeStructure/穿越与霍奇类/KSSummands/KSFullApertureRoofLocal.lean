import KSFullApertureRoofCut

namespace KSAperture
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open scoped KSRealStalk KSOctet KSSlit
open HomologicalComplex DerivedCategory
variable (U : Domain) {A B P : CochainComplex Sheaves ℤ}

theorem quasi (s : P ⟶ A) [QuasiIso s] (h : within U A) :
    QuasiIso (inclusion U P ≫ s) := by
  apply KSAperture.quasiTest
  intro p
  by_cases w : p ∈ U
  · rw [Functor.map_comp]
    let := unchanged U P w
    infer_instance
  apply (quasiIso_iff _).mpr
  intro i
  apply (quasiIsoAt_iff_exactAt _ i _).mpr
  · exact ExactAt.of_isZero (h p w i)
  exact ExactAt.of_isZero (insideCut U P p w i)

theorem orthogonal (g : cut U P ⟶ B) (h : avoiding U B) : g=0 := by
  apply Hom.ext
  funext i
  exact vanishes U (P.X i) (g.f i) (fun p w => h p w i)

end
end KSAperture