import KSFullResidueBasis

namespace KSResidue
open CategoryTheory KSPin KSJet
open scoped Matrix Manifold ContDiff
noncomputable section

open DerivedCategory

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {K L : CochainComplex C ℤ}

theorem lift [K.IsKProjective] (a : Q.obj K ⟶ Q.obj L) : ∃ f : K ⟶ L, Q.map f=a := by
  obtain ⟨g,t⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K _).surjective
    ((quotientCompQhIso C).hom.app K ≫ a ≫ (quotientCompQhIso C).inv.app L)
  obtain ⟨f,rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨f,?_⟩
  rw [←cancel_epi ((quotientCompQhIso C).hom.app K),
    ←quotientCompQhIso_hom_naturality,t]
  simp

theorem reflect [K.IsKProjective] {a b : K ⟶ L} (t : Q.map a = Q.map b) :
    Nonempty (Homotopy a b) := by
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  apply (CochainComplex.IsKProjective.Qh_map_bijective K _).injective
  rw [←cancel_mono ((quotientCompQhIso C).hom.app L),
    quotientCompQhIso_hom_naturality,quotientCompQhIso_hom_naturality,t]

theorem retract [K.IsKProjective] [L.IsKProjective]
    (a : Q.obj K ⟶ Q.obj L) (b : Q.obj L ⟶ Q.obj K) (s : a ≫ b=𝟙 _) :
    ∃ f : K ⟶ L, ∃ g : L ⟶ K, Nonempty (Homotopy (f ≫ g) (𝟙 _)) := by
  obtain ⟨f,rfl⟩ := lift a
  obtain ⟨g,rfl⟩ := lift b
  exact ⟨f,g,reflect (by rw [Q.map_comp,s,Q.map_id])⟩

end
end KSResidue