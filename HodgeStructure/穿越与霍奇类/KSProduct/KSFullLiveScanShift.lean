import KSFullLiveScanZero

namespace KSLiveScan
open CategoryTheory CategoryTheory.Limits HomologicalComplex KSScanRow KSScanSplit DerivedCategory
open scoped Matrix Manifold ContDiff
noncomputable section

universe u₁ v₁ u₂ v₂ u v
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    {E : Type u} [Category.{v} E] [Abelian E]
    (F : C ⥤ D ⥤ E) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (P : CochainComplex C ℤ) (U : CochainComplex D ℤ), CochainComplex.HasMapBifunctor P U F]
    (A : CochainComplex C ℤ) (B : CochainComplex D ℤ)
    {i j n : ℤ}
universe u' v'
variable {T : Type u'} [Category.{v'} T] [Abelian T]
    (P : C ⥤ T) [P.Additive] (H : E ⥤ T) [H.Additive]
universe w w'
variable [HasDerivedCategory.{w} E] [HasDerivedCategory.{w'} T]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    {A} {A' : CochainComplex C ℤ} (f : A ⟶ A')

theorem shiftZero {M N : CochainComplex E ℤ} (g : M ⟶ N) (m : ℤ)
    (e : (wrapped H).map g=0) : (wrapped H).map (g⟦m⟧')=0 := by
  have d := ((wrapped H).commShiftIso m).hom.naturality g
  change (wrapped H).map (g⟦m⟧') ≫ ((wrapped H).commShiftIso m).hom.app N =
    ((wrapped H).commShiftIso m).hom.app M ≫ ((wrapped H).map g)⟦m⟧' at d
  rw [e,Functor.map_zero,comp_zero] at d
  rw [←cancel_mono (((wrapped H).commShiftIso m).hom.app N),zero_comp]
  exact d

theorem vary (m : ℤ) (t : (wrapped H).map (changeFirst F B f)=0) :
    (wrapped H).map (changeFirst F (B⟦m⟧) f) = 0 := by
  let G := F.map₂CochainComplex
  let a := ((G.obj A).commShiftIso m).hom.app B
  let b := ((G.obj A').commShiftIso m).hom.app B
  have v : a ≫ (changeFirst F B f)⟦m⟧' = changeFirst F (B⟦m⟧) f ≫ b :=
    NatTrans.shift_app_comm (G.map f) m B
  rw [←cancel_mono ((wrapped H).map b),←(wrapped H).map_comp,←v,(wrapped H).map_comp,
    shiftZero H _ m t,comp_zero,zero_comp]

theorem transfer (m : ℤ) (r : AtZero F (B⟦m⟧) P H)
    (a : Q.map ((P.mapHomologicalComplex (.up ℤ)).map f)≠0) :
    (wrapped H).map (changeFirst F B f)≠0 :=
  fun t => criterion F _ P H f r a (vary F B H f m t)

end
end KSLiveScan