import CarryRank
import Mathlib.RingTheory.Ideal.Operations
namespace Sections
open Module Submodule
noncomputable section
variable (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]
    {X Y : Type*} [AddCommGroup X] [Module A X] [Module k X] [IsScalarTower k A X]
    [AddCommGroup Y] [Module A Y] [Module k Y] [IsScalarTower k A Y]
    [FiniteDimensional k X]

def dimK (P : Submodule A X) := finrank k (P.restrictScalars k)

def need (m : Ideal A) (P : Submodule A X) :=
  dimK k P - dimK k (m • P)

theorem inc {P Q : Submodule A X} (h : P ≤ Q) : dimK k P ≤ dimK k Q :=
  Submodule.finrank_mono (show P.restrictScalars k ≤ Q.restrictScalars k from h)

theorem total (m : Ideal A) (P : Submodule A X) :
    need k m P + dimK k (m • P) = dimK k P :=
  Nat.sub_add_cancel (inc k Submodule.smul_le_right)

theorem separate (f : X →ₗ[A] Y) (P : Submodule A X) :
    dimK k (P.map f) + dimK k (P ⊓ LinearMap.ker f : Submodule A X) = dimK k P :=
  map_rank (f.restrictScalars k) (P.restrictScalars k)

end
end Sections
