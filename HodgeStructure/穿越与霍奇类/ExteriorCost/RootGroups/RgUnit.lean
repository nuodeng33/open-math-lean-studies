import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace RootGroups
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

def mat (v w : V) : Module.End K V := (B w).smulRight v

theorem mat_apply (v w x : V) : mat B v w x = B w x • v := rfl

theorem mat_mul (v w x y : V) :
    mat B v w * mat B x y = B w x • mat B v y := by
  apply LinearMap.ext
  intro z
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, mat_apply, map_smul,
    smul_smul, mul_comm]

theorem mat_sl (v w : V) (c : K) : mat B (c • v) w = c • mat B v w := by
  apply LinearMap.ext
  intro x
  simp only [mat_apply, LinearMap.smul_apply, smul_smul,mul_comm]

theorem mat_sr (v w : V) (c : K) : mat B v (c • w) = c • mat B v w := by
  apply LinearMap.ext
  intro x
  simp only [mat_apply, map_smul, LinearMap.smul_apply, smul_smul,smul_eq_mul]

theorem mat_al (u v w : V) : mat B (u+v) w = mat B u w + mat B v w := by
  apply LinearMap.ext
  intro x
  simp only [mat_apply, LinearMap.add_apply,smul_add]

theorem mat_ar (u v w : V) : mat B u (v+w) = mat B u v + mat B u w := by
  apply LinearMap.ext
  intro x
  simp only [mat_apply,map_add, LinearMap.add_apply,add_smul]

end RootGroups
