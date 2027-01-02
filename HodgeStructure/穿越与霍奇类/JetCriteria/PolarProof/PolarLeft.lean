import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.LinearMap.End

namespace Polar

variable {K V E F : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

theorem undo (B : V →ₗ[K] E) (P : V →ₗ[K] F) (L : F →ₗ[K] V)
    (e : Function.LeftInverse L P) : (-B.comp L).comp P = -B := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply,LinearMap.neg_apply,e v]

theorem defect (B : V →ₗ[K] E) (P : V →ₗ[K] F) (L : F →ₗ[K] V)
    (e : Function.LeftInverse L P) (tail low : V →ₗ[K] E) :
    B + (-B.comp L).comp P - low + tail = tail - low := by
  rw [undo B P L e,add_neg_cancel,zero_sub,add_comm,sub_eq_add_neg]

end Polar
