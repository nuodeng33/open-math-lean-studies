import KSFullProductOpenPackage

namespace KSProductOpen
open CategoryTheory Opposite KSOctet KSBalanced
open scoped Matrix Manifold ContDiff
noncomputable section

variable (M N : KSSite.Sheaves) {Ω Ψ : Opened}

variable {M N} {M' N' : KSSite.Sheaves} (f : M ⟶ M') (g : N ⟶ N')

def applied (b : Bool) (Ω : Opened) :
    values M b Ω →ₗ[KSInvariant.functions (side b Ω)] values M' b Ω :=
  (f.val.app (op (side b Ω))).hom

def transport (Ω : Opened) : level M N Ω →ₗ[functions Ω] level M' N' Ω :=
  descend _ _ (RingHom.id _)
    (fun x y => word M' N' (applied f false Ω x) (applied g true Ω y))
    { add₁ := by intro x y z; rw [map_add]; exact plus _ _ _ _ _
      add₂ := by intro x y z; rw [map_add]; exact KSBalanced.sum _ _ _ _ _
      act₁ := by intro r x y; rw [map_smul]; exact times _ _ _ _ _
      act₂ := by intro r x y; rw [map_smul]; exact KSBalanced.prod _ _ _ _ _ }

theorem transportWord (x : values M false Ω) (y : values N true Ω) :
    transport f g Ω (word M N x y) =
      word M' N' (applied f false Ω x) (applied g true Ω y) :=
  point _ _ _ _ _ x y

theorem dropApply (b : Bool) (h : Ω ≤ Ψ) (x : values M b Ψ) :
    applied f b Ω (drop M b h x) = drop M' b h (applied f b Ψ x) :=
  PresheafOfModules.naturality_apply f.val (homOfLE (upper b h)).op x

end
end KSProductOpen