import KSFullPunctureDrop

namespace KSPuncture
open CategoryTheory CategoryTheory.Limits HomologicalComplex KSAperture
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open KSRectangular (Total)
open DerivedCategory
open scoped KSOctet KSSlit KSRealStalk
variable (U : Domain) (X : Total) {p : space}

abbrev outsidePart := cokernel (inclusion U X)
abbrev remove : X ⟶ outsidePart U X := cokernel.π _

theorem gone (h : p ∈ U) :
    IsZero ((mapped p).obj (outsidePart U X)) :=
  kills (mapped p) _ (unchanged U X h)

theorem offU : avoiding U (outsidePart U X) :=
  fun _ h i => atIndex (gone U X h) i

theorem remains (e : p ∉ U) : IsIso ((mapped p).map (remove U X)) := by
  have h : IsZero ((mapped p).obj (KSAperture.cut U X)) :=
    allZero _ (insideCut U X p e)
  exact reflects (mapped p) _ (h.eq_of_src _ _)

theorem drops (h : ∀ z, z ∈ U → ∀ n, ((mapped z).obj X).ExactAt n) :
    QuasiIso (remove U X) := by
  apply quasiTest
  intro z
  by_cases t : z ∈ U
  · apply (quasiIso_iff _).mpr
    intro n
    exact (quasiIsoAt_iff_exactAt _ n (h z t n)).mpr
      (ExactAt.of_isZero (offU U X z t n))
  let := remains U X t
  infer_instance

theorem restricts (h : ∀ z, z ∉ U → ∀ n, ((mapped z).obj X).ExactAt n) :
    QuasiIso (inclusion U X) := by
  apply quasiTest
  intro z
  by_cases t : z ∈ U
  · let := unchanged U X t
    infer_instance
  apply (quasiIso_iff _).mpr
  intro n
  exact (quasiIsoAt_iff_exactAt' _ n (h z t n)).mpr
    (ExactAt.of_isZero (insideCut U X z t n))

end
end KSPuncture