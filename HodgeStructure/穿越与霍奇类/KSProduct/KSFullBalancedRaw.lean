import KSFullOctetProject
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic

namespace KSBalanced
open CategoryTheory
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped Classical
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (ρ : R →+* T) (σ : S →+* T)
    (X Y : Type) [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module S Y]

abbrev raw (T X Y : Type) [CommRing T] := (X × Y) →₀ T

def one (T : Type) [CommRing T] {A B : Type} (x : A) (y : B) : raw T A B :=
  Finsupp.single (x,y) 1

inductive relation : raw T X Y → Prop
  | plus (x z : X) (y : Y) : relation (one T (x+z) y - (one T x y + one T z y))
  | sum (x : X) (y w : Y) : relation (one T x (y+w) - (one T x y + one T x w))
  | times (r : R) (x : X) (y : Y) : relation (one T (r • x) y - ρ r • one T x y)
  | prod (s : S) (x : X) (y : Y) : relation (one T x (s • y) - σ s • one T x y)

def rels : Submodule T (raw T X Y) := Submodule.span T {w | relation ρ σ X Y w}

abbrev box := raw T X Y ⧸ rels ρ σ X Y

variable {X Y}

def pair (x : X) (y : Y) : box ρ σ X Y := (rels ρ σ X Y).mkQ (one T x y)

theorem same {a b : raw T X Y} (h : relation ρ σ X Y (a-b)) :
    (rels ρ σ X Y).mkQ a=(rels ρ σ X Y).mkQ b := by
  rw [←sub_eq_zero,←map_sub]
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr (Submodule.subset_span h)

end
end KSBalanced