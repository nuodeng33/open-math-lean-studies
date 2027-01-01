import TiltInverseFromPair

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {z : ℚ} {w : ℕ} {u : ℕ → V}

def Transposed (E G : Module.End ℚ V) (z : ℚ) : Prop :=
  ∀ x, E (E (G x)) - (2*z) • E (G (E x)) + z^2 • G (E (E x)) = (1-z) • E x

theorem reverse_relation (hz : z ≠ 0) (h : Transposed E G z) :
    Divides E ((-z) • G) z⁻¹ := by
  intro x
  have hh := congrArg (fun a : V => (-(z⁻¹)) • a) (h x)
  rw [smul_add,smul_sub,smul_smul,smul_smul,smul_smul] at hh
  have l : -(z⁻¹)*(2*z) = -2 := by field_simp
  have m : -(z⁻¹)*z^2 = -z := by field_simp
  have r : -(z⁻¹)*(1-z) = 1-z⁻¹ := by field_simp; ring
  rw [l,m,r] at hh
  have l' : 2*z⁻¹*(-z) = -2 := by field_simp
  have m' : (z⁻¹)^2*(-z) = -(z⁻¹) := by field_simp
  simp only [LinearMap.smul_apply,map_smul,smul_smul,l',m']
  rw [← hh]
  module

end TiltInverse
