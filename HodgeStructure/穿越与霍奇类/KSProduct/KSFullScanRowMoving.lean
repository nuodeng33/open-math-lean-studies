import KSFullScanRowPick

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

def across (i j : ℤ) : slot F A B i j ⟶ slot F A B (i+1) j :=
  (F.map (A.d i (i+1))).app (B.X j)

def upper (i j : ℤ) : slot F A B i j ⟶ slot F A B i (j+1) :=
  (F.obj (A.X i)).map (B.d j (j+1))

def sign (n : ℤ) := (n.negOnePow : ℤ)

theorem descend (h : i+j=n) :
    enter F A B i j n h ≫ (total F A B).d n (n+1) =
      across F A B i j ≫ enter F A B (i+1) j (n+1) (by omega) +
      sign i • (upper F A B i j ≫ enter F A B i (j+1) (n+1) (by omega)) := by
  rw [enter,mapBifunctor.d_eq,comp_add,mapBifunctor.ι_D₁,mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq A B F _ (show i+1=i+1 from rfl) j _ (show i+1+j=n+1 by omega),
    mapBifunctor.d₂_eq A B F _ i (show j+1=j+1 from rfl) _ (show i+(j+1)=n+1 by omega)]
  change (1 : ℤˣ) • _ + _ = _
  rw [one_smul]
  rfl

end
end KSScanRow