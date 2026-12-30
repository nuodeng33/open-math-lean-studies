import KSFullReadoutReverse

namespace KSJoin
open KSUnary KSKoszul KSSplice
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSSingle (coords)
open KSShift (plain two)
open KSImplement (incoming outgoing)
variable {X Y Z : Type}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (z : V) (b : Bool)

def arrow (A : KSBar.Complex X) (B : KSBar.Complex Y)
    (F : KSBar.Group X →+ KSBar.Group Y) :=
  ∀ x, B.D (F x) + F (A.D x) = 0

def twoStep (A : KSBar.Complex X) (B : KSBar.Complex Y) (C : KSBar.Complex Z)
    (F : KSBar.Group X →+ KSBar.Group Y) (G : KSBar.Group Y →+ KSBar.Group Z)
    (H : KSBar.Group X →+ KSBar.Group Z) :=
  arrow A B F ∧ arrow B C G ∧ G.comp F = H

def early (x : Word → Box X) (y : Word → Box (X →ₗ[ℂ] Y))
    (S : ℕ → Word → Both Y) :=
  twoStep (two ℂ (coords false z) (coords true z)) (KSShift.one X (coords (!b) z)) (plain Y)
    (leg (KSSplice.drop z b) x) (leg (outgoing (coords (!b) z)) y)
    ((firstMap z Y).realizes 5 S)

def late (x : Word → Box (X →ₗ[ℂ] Y)) (y : Word → Box (Y →ₗ[ℂ] ℂ))
    (S : ℕ → Word → Both (X →ₗ[ℂ] ℂ)) :=
  twoStep (plain X) (KSShift.one Y (coords b z)) (two ℂ (coords false z) (coords true z))
    (leg (incoming (coords b z)) x) (leg (KSSplice.join z b) y) ((lastMap z X).realizes 5 S)

def middle (x : Word → Box (X →ₗ[ℂ] Y)) (y : Word → Box (Y →ₗ[ℂ] Z))
    (S : ℕ → Word → Both (X →ₗ[ℂ] Z)) :=
  twoStep (KSShift.one X (coords b z)) (plain Y) (KSShift.one Z (coords (!b) z))
    (leg (outgoing (coords b z)) x) (leg (incoming (coords (!b) z)) y)
    ((cross z b).realizes 5 S)

end
end KSJoin