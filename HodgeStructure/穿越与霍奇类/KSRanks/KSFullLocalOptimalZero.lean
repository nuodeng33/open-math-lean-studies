import KSFullLocalSizeDimensions

namespace KSLocalOptimal
open CategoryTheory CategoryTheory.Limits KSJet KSResidue KSLocalSize DerivedCategory
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
open KSRegular (simple)
open scoped KSProbe
variable {M : Type} [AddCommGroup M] [Module ℂ M] {A : Weight M}
    {X : V → M →+ M} {p : V} {i n : ℤ} {K L : Object p}

theorem vanishes (t : framed L i 0) : IsZero (L.X i) := by
  obtain ⟨b⟩ := t
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => b.repr.injective ?_⟩
  apply Finsupp.ext
  exact fun j => Fin.elim0 j

theorem boundedBelow (hn : 0≤n) (t : ∀ j, framed L j (profile n j)) :
    L.IsStrictlyGE (-n) := by
  apply (CochainComplex.isStrictlyGE_iff _ _).mpr
  intro i h
  exact vanishes ((outside hn (.inl h)) ▸ t i)

theorem boundedAbove (hn : 0≤n) (t : ∀ j, framed L j (profile n j)) :
    L.IsStrictlyLE n := by
  apply (CochainComplex.isStrictlyLE_iff _ _).mpr
  intro i h
  exact vanishes ((outside hn (.inr h)) ▸ t i)

theorem qualified (hn : 0≤n) (t : ∀ j, framed L j (profile n j)) :
    L.IsKProjective := by
  have : L.IsStrictlyLE n := boundedAbove hn t
  have : ∀ j, Projective (L.X j) := fun j => ModuleCat.projective_of_free (t j).some
  exact CochainComplex.isKProjective_of_projective L n

end
end KSLocalOptimal