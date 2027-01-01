import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

namespace PencilChain

variable {K H V : Type} [Field K]
variable [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V]

def prod (U : ℕ → V →ₗ[K] H) (D : ℕ → H →ₗ[K] V) (i : ℕ) :
    Module.End K H := (U i).comp (D i)

def com (A B : Module.End K H) : Module.End K H := A*B-B*A

theorem com_sq (A B : Module.End K H) (ha : A*A=0) :
    com A (com A B) = - ((2:K) • (A * B * A)) := by
  calc
    _ = A*A*B + B*(A*A) - 2 • (A*B*A) := by
      unfold com; noncomm_ring
    _ = _ := by rw [ha,zero_mul,mul_zero,zero_add,zero_sub,two_smul,two_smul]

theorem shift (A B : Module.End K H) :
    (1+A)*B*(1+A) - B = A*B + B*A + A*B*A := by noncomm_ring

end PencilChain
