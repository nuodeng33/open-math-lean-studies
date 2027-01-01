import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-! The coefficient used before alternating over all 2k entries. -/

noncomputable section
namespace SweepPf
open Function
abbrev Slot (k : ℕ) := Fin k × Bool

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {k : ℕ}

def pairs (Q : E →ₗ[K] E →ₗ[K] K) (v : Slot k → E) : K :=
  ∏ i : Fin k, Q (v (i, false)) (v (i, true))

theorem replace (Q : E →ₗ[K] E →ₗ[K] K) (v : Slot k → E)
    (i : Fin k) (b : Bool) (x : E) :
    pairs Q (update v (i, b) x) =
      (if b then Q (v (i, false)) x else Q x (v (i, true))) *
        ∏ j ∈ Finset.univ.erase i, Q (v (j, false)) (v (j, true)) := by
  unfold pairs
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · cases b <;> simp
  · apply Finset.prod_congr rfl
    intro j hj
    have h := (Finset.mem_erase.mp hj).1
    simp [update, h]

def pairForm (Q : E →ₗ[K] E →ₗ[K] K) (k : ℕ) :
    (Slot k → E) →ₘₗ[K] K :=
  MultilinearMap.mk' (pairs Q)
    (by
      rintro v ⟨i,b⟩ x y
      cases b <;> simp [replace, add_mul])
    (by
      rintro v ⟨i,b⟩ c x
      cases b <;> simp [replace, mul_assoc])

def signed (Q : E →ₗ[K] E →ₗ[K] K) (v : Slot k → E)
    (σ : Equiv.Perm (Slot k)) : K :=
  Equiv.Perm.sign σ • pairs Q (v ∘ σ)

theorem signed_sum (Q : E →ₗ[K] E →ₗ[K] K) (v : Slot k → E) :
    ∑ σ, signed Q v σ = (pairForm Q k).alternatization v := by
  rw [MultilinearMap.alternatization_apply]
  rfl
end SweepPf
