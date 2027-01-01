import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PowerSlots

variable {p : ℕ}

def moment {ι : Type} [Fintype ι] (u a : ι → ℚ) (j : ℕ) : ℚ :=
  ∑ i, a i * u i ^ j

def table (u : Fin p → ℚ) : (Fin p → ℚ) →ₗ[ℚ] (Fin p → ℚ) where
  toFun a j := moment u a (j.val + 1)
  map_add' a b := by
    ext j
    simp [moment, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    ext j
    simp [moment, Finset.mul_sum, mul_assoc]

theorem table_injective (u : Fin p → ℚ) (hu : Function.Injective u)
    (h0 : ∀ i, u i ≠ 0) : Function.Injective (table u) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h : (fun i => a i * u i) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro j
    change ∑ i, a i * u i * u i ^ j.val = 0
    have he : moment u a (j.val + 1) = 0 := congrFun ha j
    simpa [moment, pow_succ', mul_assoc] using he
  ext i
  exact (mul_eq_zero.mp (congrFun h i)).resolve_right (h0 i)

theorem solve (u : Fin p → ℚ) (hu : Function.Injective u)
    (h0 : ∀ i, u i ≠ 0) (v : Fin p → ℚ) :
    ∃ a, ∀ j : Fin p, moment u a (j.val+1) = v j := by
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.mp
    (table_injective u hu h0)) v
  exact ⟨a, fun j => congrFun ha j⟩

end PowerSlots
