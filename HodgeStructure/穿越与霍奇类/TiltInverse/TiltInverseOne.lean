import TiltInverseNonzero

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {S T : Module.End ℚ V} {A : Subalgebra ℚ (Module.End ℚ V)}

def improve (S T : Module.End ℚ V) (a : ℚ) := S + a⁻¹ • (1 - S*T)

theorem improve_mem (h : S ∈ A) (g : T ∈ A) (a : ℚ) : improve S T a ∈ A :=
  A.add_mem h (A.smul_mem (A.sub_mem A.one_mem (A.mul_mem h g)) _)

theorem keep {x : V} {b : ℚ} (g : T x = b • x) (h : S (T x) = x) (a : ℚ) : improve S T a (T x) = x := by
  have eq : S (T (T x)) = T x := by
    calc
      _ = S (T (b • x)) := by rw [← g]
      _ = T x := by rw [map_smul,map_smul,h,g]
  unfold improve
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,mul_apply_eq_comp,
    one_apply_eq_self,eq,h,sub_self,smul_zero,add_zero]

theorem add_new {x : V} {a : ℚ} (S : Module.End ℚ V) (h : T x = a • x) (ha : a ≠ 0) :
    improve S T a (T x) = x := by
  unfold improve
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,one_apply_eq_self,
      mul_apply_eq_comp,h,map_smul,map_smul,map_smul,smul_sub,inv_smul_smul₀ ha,inv_smul_smul₀ ha]
  rw [h,map_smul]
  abel

end TiltInverse
