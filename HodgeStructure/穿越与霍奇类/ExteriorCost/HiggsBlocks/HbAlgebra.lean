import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

namespace HiggsBlocks
variable {W Y : Type}
variable [AddCommGroup W] [Module ℚ W] [AddCommGroup Y] [Module ℚ Y]

def braid (E : W →ₗ[ℚ] Y) (D : Y →ₗ[ℚ] W) : Module.End ℚ Y :=
  1 + E.comp D

def Link (N : Module.End ℚ W) (E : W →ₗ[ℚ] Y) (D : Y →ₗ[ℚ] W) : Prop :=
  ∀ y, D (E y) = - (2:ℚ) • y - N y

theorem move (E : W →ₗ[ℚ] Y) (D : Y →ₗ[ℚ] W) (x : Y) :
    braid E D x = x + E (D x) := rfl

theorem linear {N : Module.End ℚ W} {E : W →ₗ[ℚ] Y} {D : Y →ₗ[ℚ] W} (L : Link N E D) (y : W) :
    braid E D (E y) = -(E y) - E (N y) := by
  rw [move, L, map_sub, map_smul]
  module

theorem raw {N : Module.End ℚ W} (a b : W) :
    (a + (b-a) + N (b-a),a) = (a,b) + (-(a-b) - N (a-b),a-b) := by
  ext <;> simp only [Prod.fst_add,Prod.snd_add,map_sub] <;> module

end HiggsBlocks
