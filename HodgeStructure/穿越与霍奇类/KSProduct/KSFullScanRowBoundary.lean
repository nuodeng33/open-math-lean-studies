import KSFullScanRowMoving

namespace KSScanRow
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
open scoped Matrix Manifold ContDiff
noncomputable section

universe u₁ v₁ u₂ v₂ u v
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    {E : Type u} [Category.{v} E] [Preadditive E]
    (F : C ⥤ D ⥤ E) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (P : CochainComplex C ℤ) (U : CochainComplex D ℤ), CochainComplex.HasMapBifunctor P U F]
    (A : CochainComplex C ℤ) (B : CochainComplex D ℤ)
    {i j n : ℤ}

/-- Projection onto the summand whose second degree is zero. -/
def project (n : ℤ) := leave F A B n 0 n (add_zero _)
def before (n : ℤ) := leave F A B (n+1) (-1) n (by omega)
def inc (n : ℤ) := enter F A B n 0 n (add_zero _)

theorem split (n : ℤ) : inc F A B n ≫ project F A B n = 𝟙 _ :=
  same F A B (add_zero n)

theorem incD (n : ℤ) :
    inc F A B n ≫ (total F A B).d n (n+1) =
      across F A B n 0 ≫ inc F A B (n+1) +
        sign n • (upper F A B n 0 ≫ enter F A B n 1 (n+1) rfl) :=
  descend F A B (add_zero n)

theorem extract (h : i+j=n) :
    enter F A B i j n h ≫ (total F A B).d n (n+1) ≫ project F A B (n+1) =
      across F A B i j ≫ enter F A B (i+1) j (n+1) (by omega) ≫ project F A B (n+1) +
        sign i • (upper F A B i j ≫ enter F A B i (j+1) (n+1) (by omega) ≫ project F A B (n+1)) := by
  rw [←Category.assoc,descend,add_comp,zsmul_comp,Category.assoc,Category.assoc]

theorem projectD (n : ℤ) :
    (total F A B).d n (n+1) ≫ project F A B (n+1) =
      project F A B n ≫ across F A B n 0 +
      sign (n+1) • (show (total F A B).X n ⟶ slot F A B (n+1) 0 from
        before F A B n ≫ upper F A B (n+1) (-1)) := by
  apply mapBifunctor.hom_ext
  intro i j h
  change i+j=n at h
  change enter F A B i j n h ≫ _ = enter F A B i j n h ≫ _
  rw [extract,comp_add,comp_zsmul,←Category.assoc (enter F A B i j n h),
    ←Category.assoc (enter F A B i j n h)]
  unfold project before
  by_cases c : j=0
  · subst j
    have a : i=n := by omega
    subst i
    rw [same,other F A B _ _ (show (0:ℤ)+1≠0 by decide),same,
      other F A B _ _ (show (0:ℤ)≠-1 by decide),Category.comp_id,
      comp_zero,zero_comp,smul_zero,smul_zero,add_zero,add_zero,Category.id_comp]
  by_cases s : j = -1
  · subst j
    have a : i=n+1 := by omega
    subst i
    erw [other F A B _ _ c,same,other F A B _ _ c,same,comp_zero,zero_comp,
      Category.comp_id,Category.id_comp]
  rw [other F A B _ _ c,other F A B _ _ (show j+1≠0 by omega),
    other F A B _ _ c,other F A B _ _ s,comp_zero,comp_zero,zero_comp,zero_comp,
    smul_zero,smul_zero]

end
end KSScanRow