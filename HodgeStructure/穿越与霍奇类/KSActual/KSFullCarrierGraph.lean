import KSFullCarrierTransfer

namespace KSCarrier
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

structure Objects (C : Type u) where
  root : C
  west : Bool → C
  center : Bool → C
  east : Bool → C
  finish : C

structure Arrows (U : Objects C) where
  α : ∀ i, ShiftedHom U.root (U.west i) (1:ℤ)
  β : ∀ p i, ShiftedHom (U.west i) (U.center p) (1:ℤ)
  γ : ∀ p j, ShiftedHom (U.center p) (U.east j) (1:ℤ)
  δ : ∀ j, ShiftedHom (U.east j) U.finish (1:ℤ)

structure Relabel (U V : Objects C) where
  root : U.root ≅ V.root
  west : ∀ i, U.west i ≅ V.west i
  center : ∀ p, U.center p ≅ V.center p
  east : ∀ j, U.east j ≅ V.east j
  finish : U.finish ≅ V.finish

variable {U U' : Objects C} (r : Relabel U U') (x : Arrows U)

def carry : Arrows U' where
  α i := changeAlong r.root (r.west i) (x.α i)
  β p i := changeAlong (r.west i) (r.center p) (x.β p i)
  γ p j := changeAlong (r.center p) (r.east j) (x.γ p j)
  δ j := changeAlong (r.east j) r.finish (x.δ j)

def opening (p i : Bool) :=
  ShiftedHom.comp (x.α i) (x.β p i) (show (1:ℤ)+1=2 by decide)
def crossing (i j p : Bool) :=
  ShiftedHom.comp (x.β p i) (x.γ p j) (show (1:ℤ)+1=2 by decide)
def closing (p j : Bool) :=
  ShiftedHom.comp (x.γ p j) (x.δ j) (show (1:ℤ)+1=2 by decide)

theorem first (p i : Bool) :
    opening (carry r x) p i=changeAlong r.root (r.center p) (opening x p i) :=
  retains _ _ _ _ _ _

theorem middle (i j p : Bool) :
    crossing (carry r x) i j p=changeAlong (r.west i) (r.east j) (crossing x i j p) :=
  retains _ _ _ _ _ _

theorem last (p j : Bool) :
    closing (carry r x) p j=changeAlong (r.center p) r.finish (closing x p j) :=
  retains _ _ _ _ _ _

end
end KSCarrier