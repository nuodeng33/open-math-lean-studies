import PrimeDebitTypes
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace PrimeDebit

theorem table : ∀ p ∈ List.range 23, 5 ≤ p → Nat.Prime p → p ∈ primes := by
  decide

theorem listed {p : ℕ} (hp : p.Prime) (lo : 5 ≤ p) (hi : p-1 ≤ 21) :
    p ∈ primes := table p (List.mem_range.mpr (by omega)) lo hp

variable {F : Type*} [Field F]

def leftSide (z : F) := (1+z⁻¹)*(1-z^2)*(1-z⁻¹)

theorem factor (z : F) (ne : z ≠ 0) :
    z^4 * (leftSide z - leftSide (z^2)) = (z^2 - 1)*(z^6 - 1) := by
  have h := mul_inv_cancel₀ ne
  unfold leftSide
  rw [← inv_pow]
  calc
    _ = (z^2 - 1)*(z^6 - 1) +
        ((z*z⁻¹)^4 - 1) - z^2*((z*z⁻¹)^2 - 1) +
        z^4*((z*z⁻¹)^2 - (z*z⁻¹)^4) := by ring
    _ = _ := by simp [h]

theorem impossible {z : F} (ne : z ≠ 0) (h₂ : z^2 ≠ 1) (h₆ : z^6 ≠ 1)
    (e : leftSide z = leftSide (z^2)) : False := by
  have h := factor z ne
  rw [e,sub_self,mul_zero] at h
  exact mul_ne_zero (sub_ne_zero.mpr h₂) (sub_ne_zero.mpr h₆) h.symm

def Common (xs : List ℕ) : Prop := ∀ r ∈ xs, r = 2

theorem another {z : F} (ne : z ≠ 0) (h₂ : z^2 ≠ 1) (h₆ : z^6 ≠ 1)
    (xs : List ℕ)
    (tr : Common xs → leftSide z = (xs.length:F))
    (tr' : Common xs → leftSide (z^2) = (xs.length:F)) :
    ∃ r ∈ xs, r ≠ 2 := by
  by_contra! h
  have a : Common xs := h
  exact impossible ne h₂ h₆ ((tr a).trans (tr' a).symm)

end PrimeDebit
