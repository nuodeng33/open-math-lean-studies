import KSFullBoxAtFactors

namespace KSSumSwap
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

universe u₁ v₁ u₂ v₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {I J : Type} (X : GradedObject I C) (Y : GradedObject I D)
  (p : I → J) [X.HasMap p] [Y.HasMap p]
  (H : D ⥤ C) [∀ L : Type, PreservesColimitsOfShape (Discrete L) H]
  (σ : ∀ i, X i ≅ H.obj (Y i)) (j : J)

def diagram :
    Discrete.functor (X.mapObjFun p j) ≅ Discrete.functor (Y.mapObjFun p j) ⋙ H :=
  Discrete.natIso fun i => σ i.as.val

def transported :
    IsColimit ((Cocone.precompose (diagram X Y p H σ j).hom).obj (H.mapCocone (Y.cofanMapObj p j))) :=
  (IsColimit.precomposeHomEquiv (diagram X Y p H σ j) _).symm
    (isColimitOfPreserves H (Y.isColimitCofanMapObj p j))

def iso : X.mapObj p j ≅ H.obj (Y.mapObj p j) :=
  (X.isColimitCofanMapObj p j).coconePointUniqueUpToIso (transported X Y p H σ j)

theorem component (i : I) (h : p i=j) :
    X.ιMapObj p i j h ≫ (iso X Y p H σ j).hom =
      (σ i).hom ≫ H.map (Y.ιMapObj p i j h) :=
  (X.isColimitCofanMapObj p j).fac
    ((Cocone.precompose (diagram X Y p H σ j).hom).obj (H.mapCocone (Y.cofanMapObj p j)))
    ⟨⟨i,h⟩⟩

end
end KSSumSwap