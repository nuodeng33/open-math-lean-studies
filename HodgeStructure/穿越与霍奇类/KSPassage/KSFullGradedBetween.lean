import KSFullGradedArrows

namespace KSGraded
open KSChannel KSClasses
open scoped Matrix Manifold ContDiff
noncomputable section

open KSRidge (Diagram r left right last here)
open KSPorts (onSupport)
open KSDeck (V)
open KSBlock (defaultD)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {s t : Fin 6} {L : Diagram X Y Z}

variable (h : Proper s t L)

def start (p i : Bool) (z : V) (l : ℤ) :
    H (source z) l →ₗ[ℂ] H (center (X:=Y)) (l+1+1) :=
  joined (source z) (enters i z) center (a h i z) (b h p i z) l

def middle (i j p : Bool) (z : V) (l : ℤ) :
    H (enters (X:=X) i z) l →ₗ[ℂ] H (leaves (X:=Z) s t j z) (l+1+1) :=
  joined (enters i z) center (leaves s t j z) (b h p i z) (c h p j z) l

def finish (p j : Bool) (z : V) (l : ℤ) :
    H (center (X:=Y)) l →ₗ[ℂ] H (target s t z) (l+1+1) :=
  joined center (leaves s t j z) (target s t z) (c h p j z) (d h j z) l

def relation :=
  (∀ p z l, start h p false z l - start h p true z l = 0) ∧
  (∀ i j z l, middle h i j false z l - middle h i j true z l = 0) ∧
  (∀ p z l, finish h p false z l - finish h p true z l = 0)

def detected (u : Bool → Bool → Fin 6) :=
  (∀ p i z, onSupport s z → ∃ l, start h p i z l ≠ 0) ∧
  (∀ i j p z, here s (u i j) z → ∃ l, middle h i j p z l ≠ 0) ∧
  (∀ p j z, here s t z → ∃ l, finish h p j z l ≠ 0)

end
end KSGraded