import HbPair
import Mathlib.LinearAlgebra.Quotient.Basic

namespace HiggsBlocks
variable {W Y Z : Type}
variable [AddCommGroup W] [Module ℚ W] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup Z] [Module ℚ Z]

def delta (R : Z →ₗ[ℚ] W × W) : Z →ₗ[ℚ] W :=
  (LinearMap.fst ℚ W W - LinearMap.snd ℚ W W).comp R

def Twist (S : W →ₗ[ℚ] Z) (R : Z →ₗ[ℚ] W × W) : Module.End ℚ Z :=
  braid S (delta R)

def Slots (N : Module.End ℚ W) (S : W →ₗ[ℚ] Z) (R : Z →ₗ[ℚ] W × W) : Prop :=
  ∀ v, R (S v) = spill N v

variable {N : Module.End ℚ W} {S : W →ₗ[ℚ] Z} {R : Z →ₗ[ℚ] W × W}

theorem two_vals (h : Slots N S R) (z : Z) : R (Twist S R z) = turn N (R z) := by
  rw [Twist,move,map_add,h]
  exact (raw (N := N) (R z).1 (R z).2).symm

theorem through (h : Slots N S R) (z : Z) :
    boundary N (R (Twist S R z)) = boundary N (R z) := by
  rw [two_vals h,boundary_turn]

theorem pure (h : Slots N S R) (v : W) : boundary N (R (S v)) = 0 := by
  rw [h,local_zero]

end HiggsBlocks
