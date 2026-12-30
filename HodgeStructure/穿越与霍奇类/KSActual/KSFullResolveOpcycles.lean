import KSFullRestrictKernel

namespace KSResolve
open CategoryTheory HomologicalComplex KSRestrict
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R : Type} [Ring R] {S T : ShortComplex (ModuleCat.{0} R)}
    {B : ModuleCat.{0} R}

/-- An elementary test for the last differential in a complex of genuine modules. -/
theorem descent (r : S.X₂ ⟶ B) (v : S.f ≫ r=0)
    (a : Function.Surjective r) (e : ∀ x, r x=0 → ∃ y, S.f y=x) :
    IsIso (S.descOpcycles r v) := by
  have t (x : S.X₂) : S.descOpcycles r v (S.pOpcycles x)=r x := by
    rw [←ModuleCat.comp_apply,S.p_descOpcycles]
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply (injective_iff_map_eq_zero (S.descOpcycles r v).hom).mpr
    intro x h
    obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective S.pOpcycles).mp inferInstance x
    obtain ⟨z,rfl⟩ := e y ((t y).symm.trans h)
    rw [←ModuleCat.comp_apply,S.f_pOpcycles]
    rfl
  intro y
  obtain ⟨x,rfl⟩ := a y
  exact ⟨S.pOpcycles x,t x⟩

theorem quasi (f : S ⟶ T) (b : T.X₂ ≅ B) (r : S.X₂ ⟶ B)
    (d : f.τ₂ ≫ b.hom=r) (g : S.g=0) (v : T.f=0) (w : T.g=0)
    (a : Function.Surjective r) (e : ∀ x, r x=0 → ∃ y, S.f y=x) :
    ShortComplex.QuasiIso f := by
  have u : S.f ≫ r=0 := by
    rw [←d,←Category.assoc,←f.comm₁₂,v,CategoryTheory.Limits.comp_zero,CategoryTheory.Limits.zero_comp]
  rw [ShortComplex.quasiIso_iff_isIso_descOpcycles f g v w]
  have y : S.f ≫ f.τ₂=0 := by rw [←f.comm₁₂,v,CategoryTheory.Limits.comp_zero]
  have s : S.descOpcycles f.τ₂ y ≫ b.hom=S.descOpcycles r u := by
    rw [←cancel_epi S.pOpcycles,←Category.assoc,S.p_descOpcycles,d,S.p_descOpcycles]
  have h : IsIso (S.descOpcycles f.τ₂ y ≫ b.hom) := by rw [s]; exact descent r u a e
  exact IsIso.of_isIso_comp_right _ b.hom

end
end KSResolve