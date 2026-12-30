import KSFullCobStabilizer

namespace KSTurn
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open Module
open KSDeck (Γ V Sec)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B]

structure Map (U : KSDeck.System A) (W : KSDeck.System B) where
  lin : A →ₗ[ℂ] B
  faithful : Function.Injective lin
  move : ∀ a z x, lin (U.U a z x) = W.U a z (lin x)

theorem Map.inverse {U : KSDeck.System A} {W : KSDeck.System B} (L : Map U W)
    (a : Γ) (z : V) (x : A) :
    L.lin ((U.U a z).symm x) = (W.U a z).symm (L.lin x) := by
  apply (W.U a z).injective
  rw [←L.move,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

def identity (U : KSDeck.System A) : Map U U :=
  ⟨LinearMap.id,fun _ _ h => h,fun _ _ _ => rfl⟩

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
variable (U : KSDeck.System A) (W : KSDeck.System B)

def dual := U.hom KSDeck.System.constant

def evaluation : Map U (dual (dual U)) where
  lin := Dual.eval ℂ A
  faithful := (evalEquiv ℂ A).injective
  move := by
    intro a z x
    apply LinearMap.ext
    intro φ
    rfl

def transpose : Map (U.hom W) ((dual W).hom (dual U)) where
  lin := Dual.transpose
  faithful := by
    intro f g h
    apply LinearMap.ext
    intro x
    apply (evalEquiv ℂ B).injective
    apply LinearMap.ext
    intro φ
    exact DFunLike.congr_fun (DFunLike.congr_fun h φ) x
  move := by
    intro a z x
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro t
    rfl

end
end KSTurn