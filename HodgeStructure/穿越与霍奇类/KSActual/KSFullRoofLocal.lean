import KSFullRoofCut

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

theorem quasi (s : P ⟶ A) [QuasiIso s] (h : within k U A) :
    QuasiIso (inclusion k U P ≫ s) := by
  apply KSEscape.quasiTest k
  intro p
  by_cases w : planeMap k p ∈ U
  · rw [Functor.map_comp]
    let := unchanged k U P w
    infer_instance
  apply (quasiIso_iff _).mpr
  intro i
  apply (quasiIsoAt_iff_exactAt _ i _).mpr
  · exact ExactAt.of_isZero (h p w i)
  exact ExactAt.of_isZero (insideCut k U P p w i)

theorem orthogonal (g : cut k U P ⟶ B) (h : avoiding k U B) : g=0 := by
  apply Hom.ext
  funext i
  exact vanishes k U (P.X i) (g.f i) (fun p w => h p w i)

end
end KSRoof