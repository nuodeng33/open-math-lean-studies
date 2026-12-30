import KSFinalHdLinear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

namespace KSFinal
namespace HalfDensity

open Finset

open Module
variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (T : Module.End ℚ E)

/-- Tensoring with a two-dimensional square-zero block adds this
operator to the previous one. First coordinate u, second coordinate ξ. -/
def step : Module.End ℚ (E × E) where
  toFun x := (T x.1,x.1 + T x.2)
  map_add' := by
    intro a b
    simp
    abel
  map_smul' := by intro a x; simp [smul_add]

theorem step_power (k : ℕ) (x : E × E) :
    (step T ^ (k+1)) x =
      ((T ^ (k+1)) x.1,(T ^ k) (((k+1:ℕ):ℚ) • x.1 + T x.2)) := by
  induction k with
  | zero => simp [step]
  | succ k ih =>
    rw [pow_succ' (step T) (k+1),mul_apply_eq_comp,ih]
    change ((T ((T ^ (k+1)) x.1)),(T ^ (k+1)) x.1 +
      T ((T ^ k) (((k+1:ℕ):ℚ) • x.1 + T x.2))) = _
    rw [pow_succ' T (k+1),mul_apply_eq_comp]
    apply Prod.ext
    · rfl
    simp only [pow_succ' T k,mul_apply_eq_comp,map_add,map_smul,
      Nat.cast_succ,add_smul,one_smul]
    abel

theorem step_iff (k : ℕ) (a b : E) :
    (a,b) ∈ LinearMap.ker (step T ^ (k+1)) ↔
      (((k+1:ℕ):ℚ) • a + T b) ∈ LinearMap.ker (T ^ k) ∧
      b ∈ LinearMap.ker (T ^ (k+2)) := by
  simp only [LinearMap.mem_ker,step_power,Prod.mk_eq_zero]
  have eq : T ((T ^ k) (((k+1:ℕ):ℚ) • a + T b)) =
      ((k+1:ℕ):ℚ) • (T ^ (k+1)) a + (T ^ (k+2)) b := by
    rw [map_add,map_smul,map_add,map_smul,pow_succ T (k+1),mul_apply_eq_comp,
      pow_succ' T k]
    rfl
  constructor
  · rintro ⟨x,y⟩
    rw [y,map_zero,x,smul_zero,zero_add] at eq
    exact ⟨y,eq.symm⟩
  rintro ⟨y,bz⟩
  rw [y,map_zero,bz,add_zero] at eq
  have p : ((k+1:ℕ):ℚ) ≠ 0 := by positivity
  exact ⟨(smul_eq_zero.mp eq.symm).resolve_left p,y⟩

end HalfDensity
end KSFinal
