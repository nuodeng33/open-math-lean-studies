import KSFullRealStalkInverse

namespace KSBoxLocal
open CategoryTheory KSBalanced
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (ρ : R →+* T) (σ : S →+* T)
    {X X' X'' : ModuleCat.{0} R} {Y Y' Y'' : ModuleCat.{0} S}
    (f : X ⟶ X') (g : Y ⟶ Y') (r : X' ⟶ X'') (s : Y' ⟶ Y'')

def obj (X : ModuleCat.{0} R) (Y : ModuleCat.{0} S) : ModuleCat.{0} T :=
  ModuleCat.of T (box ρ σ X Y)

theorem bilinear : Law ρ σ (RingHom.id T) (fun x y => pair ρ σ (f x) (g y)) :=
    { add₁ := by
        intro x u y
        change pair _ _ (f.hom (x+u)) (g y)=_
        rw [map_add,plus]
      add₂ := by
        intro x y v
        change pair _ _ (f x) (g.hom (y+v))=_
        rw [map_add,KSBalanced.sum]
      act₁ := by
        intro a x y
        change pair _ _ (f.hom (a • x)) (g y)=_
        rw [map_smul,times]
        rfl
      act₂ := by
        intro a x y
        change pair _ _ (f x) (g.hom (a • y))=_
        rw [map_smul,KSBalanced.prod]
        rfl }

def function : box ρ σ X Y →ₗ[T] box ρ σ X' Y' :=
  descend _ _ (RingHom.id T) (fun x y => pair ρ σ (f x) (g y)) (bilinear ρ σ f g)

def map : obj ρ σ X Y ⟶ obj ρ σ X' Y' :=
  ModuleCat.ofHom (R:=T) (X:=box ρ σ X Y) (Y:=box ρ σ X' Y') (function ρ σ f g)

theorem acts (x : X) (y : Y) :
    map ρ σ f g (pair ρ σ x y) = pair ρ σ (f x) (g y) :=
  point _ _ _ _ (bilinear ρ σ f g) x y

theorem ext {u v : obj ρ σ X Y ⟶ obj ρ σ X' Y'}
    (h : ∀ x : X, ∀ y : Y, u (pair ρ σ x y) = v (pair ρ σ x y)) : u=v := by
  apply ModuleCat.hom_ext
  exact KSBalanced.unique ρ σ (RingHom.id T)
    (show box ρ σ X Y →ₗ[T] box ρ σ X' Y' from u.hom)
    (show box ρ σ X Y →ₗ[T] box ρ σ X' Y' from v.hom) h

end
end KSBoxLocal