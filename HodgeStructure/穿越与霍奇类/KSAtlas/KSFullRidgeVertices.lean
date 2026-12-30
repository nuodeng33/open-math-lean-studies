import KSFullPortsCarry

namespace KSRidge
open KSLane KSBlock KSPorts
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (Lift grid reset)
open KSSingle (move)
open KSSeed (Period)
open KSRecode (switch summed expanded)
open KSSplice (firstMap lastMap cross)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable (s t : Fin 6)

abbrev R := Γ →₀ stage
abbrev R' := Γ → stage
abbrev B (X : Type) [AddCommGroup X] := Period →₀ singleBar X
abbrev P (X : Type) [AddCommGroup X] := KSBar.Group X
abbrev C (X : Type) [AddCommGroup X] := Period → singleBar X

def r (z : V) := total (doubleD z)
def last (z : V) := product (doubleD (move s t z))
def left (X : Type) [AddCommGroup X] [Module ℂ X] (i : Bool) (z : V) :=
  total (oneD z i X)
def right (X : Type) [AddCommGroup X] [Module ℂ X] (j : Bool) (z : V) :=
  product (oneD (move s t z) j X)

/-- All arrows fixed once in the source chart, with a single transfer
from the middle row to the destination chart. -/
structure Diagram (X Y Z : Type) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] where
  a : Bool → V → R →+ B X
  b : Bool → Bool → V → B X →+ P Y
  c : Bool → Bool → V → P Y →+ C Z
  d : Bool → V → C Z →+ R'

namespace Diagram
variable (L : Diagram X Y Z)
def start (p i : Bool) (z : V) := (L.b p i z).comp (L.a i z)
def path (i j p : Bool) (z : V) := (L.c p j z).comp (L.b p i z)
def close (p j : Bool) (z : V) := (L.d j z).comp (L.c p j z)

def maps :=
  (∀ i z, signed (r z) (left X i z) (L.a i z)) ∧
  (∀ p i z, signed (left X i z) (defaultD Y) (L.b p i z)) ∧
  (∀ p j z, signed (defaultD Y) (right s t Z j z) (L.c p j z)) ∧
  (∀ j z, signed (right s t Z j z) (last s t z) (L.d j z))

end Diagram

end
end KSRidge