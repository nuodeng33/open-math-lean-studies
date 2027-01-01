import OddLiftMain

namespace OddLift

open Matrix Module TensorProduct

variable {L ι : Type*} [Field L] [Fintype ι]

def SimpleLine (A : Matrix ι ι L) (a : L) : Prop :=
  ∃ v : ι → L, v ≠ 0 ∧ A *ᵥ v = a • v ∧ ∀ w : ι → L, A *ᵥ w = a • w → ∃ z : L, w = z • v

omit [Fintype ι] in
theorem unit_vector {v : ι → L} {j : ι} (hj : v j ≠ 0) :
    ((v j)⁻¹ • v) j = 1 := by
  exact inv_mul_cancel₀ hj

omit [Fintype ι] in
theorem scale {v : ι → L} {j : ι} (hj : v j ≠ 0) (z : L) :
    z • v = (z • v) j • ((v j)⁻¹ • v) := by
  rw [smul_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_inv_cancel₀ hj,mul_one]

end OddLift
