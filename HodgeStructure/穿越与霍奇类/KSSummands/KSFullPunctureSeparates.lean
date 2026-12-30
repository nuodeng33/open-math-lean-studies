import KSFullPunctureRemove

namespace KSPuncture
open CategoryTheory CategoryTheory.Limits HomologicalComplex KSAperture
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open KSRectangular (Total)
open DerivedCategory
open scoped KSOctet KSSlit KSRealStalk
variable (U : Domain) (X : Total) {p : space}

/-- Disjoint cohomological supports imply derived orthogonality in every shift.
Only one open set is needed, with no normality hypothesis. -/
theorem orthogonal (Y : Total)
    (a : ∀ z, z ∉ U → ∀ n, ((mapped z).obj X).ExactAt n)
    (b : ∀ z, z ∈ U → ∀ n, ((mapped z).obj Y).ExactAt n)
    {n : ℤ} (f : ShiftedHom (Q.obj X) (Q.obj Y) n) : f=0 := by
  let := restricts U X a
  let := drops U Y b
  change (f : Q.obj X ⟶ (Q.obj Y)⟦n⟧)=0
  rw [←cancel_epi (Q.map (inclusion U X)),comp_zero,
    ←cancel_mono ((Q.map (remove U Y))⟦n⟧'),zero_comp]
  exact KSAperture.shifted U (insideCut U X) (offU U Y) _

end
end KSPuncture