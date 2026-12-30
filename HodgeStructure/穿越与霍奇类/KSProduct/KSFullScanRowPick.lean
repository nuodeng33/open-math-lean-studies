import KSFullFixedSideSheafRight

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

abbrev total := mapBifunctor A B F (.up ℤ)
abbrev slot (i j : ℤ) := (F.obj (A.X i)).obj (B.X j)

def enter (i j n : ℤ) (h : i+j=n) : slot F A B i j ⟶ (total F A B).X n :=
  ιMapBifunctor A B F (.up ℤ) i j n h

def choose (i j r s : ℤ) (h : i+j=r+s) : slot F A B i j ⟶ slot F A B r s :=
  if e : j=s then eqToHom (by
    have u : i=r := by omega
    rw [e,u]) else 0

def leave (i j n : ℤ) (h : i+j=n) : (total F A B).X n ⟶ slot F A B i j :=
  mapBifunctorDesc (K₁:=A) (K₂:=B) (F:=F) (c:=.up ℤ) (j:=n)
    (fun r s e => choose F A B r s i j (e.trans h.symm))

theorem compare (r s : ℤ) (h : i+j=n) (e : r+s=n) :
    enter F A B i j n h ≫ leave F A B r s n e =
      choose F A B i j r s (h.trans e.symm) := by
  rw [enter,leave,ι_mapBifunctorDesc]

theorem same (h : i+j=n) :
    enter F A B i j n h ≫ leave F A B i j n h = 𝟙 _ := by
  rw [compare,choose,dite_eq_left rfl]
  rfl

theorem other {r s : ℤ} (h : i+j=n) (e : r+s=n) (t : j≠s) :
    enter F A B i j n h ≫ leave F A B r s n e = 0 := by
  rw [compare,choose,dite_eq_right t]

end
end KSScanRow