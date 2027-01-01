import OddLiftOdd

namespace OddLift

open Matrix Module TensorProduct

variable {F L E : Type*} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]

def other : E →+* L ⊗[F] E :=
  (Algebra.TensorProduct.includeRight : E →ₐ[F] L ⊗[F] E).toRingHom

theorem same_base (x : F) :
    algebraMap L (L ⊗[F] E) (algebraMap F L x) = other (F := F) (L := L) (algebraMap F E x) := by
  exact Algebra.TensorProduct.tmul_one_eq_one_tmul (A := L) (B := E) x

theorem odd_base (h : Odd (finrank F E)) : Odd (finrank L (L ⊗[F] E)) := by
  rw [Module.finrank_baseChange]
  exact h

end OddLift
