import TiltInverseModel

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {z : ℚ} {w : ℕ} {u : ℕ → V}

theorem swap_coeff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hz : Safe z) :
    coeff z⁻¹ (a+b) a = (-z)*coeff z (a+b) b := by
  have hb₁ := denom hz.1 (different hz) (show 0 < a+b by omega)
  have hb₂ := denom (safe_inv hz).1 (different (safe_inv hz)) (show 0 < a+b by omega)
  unfold coeff
  rw [← mul_div_assoc, div_eq_div_iff hb₂ hb₁]
  unfold top bottom
  simp only [Nat.cast_add,pow_add,inv_pow]
  have nz := hz.1
  field_simp
  ring

end TiltInverse
