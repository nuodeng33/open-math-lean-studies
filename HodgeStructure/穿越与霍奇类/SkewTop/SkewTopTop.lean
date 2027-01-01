import SkewTopFormula

namespace SkewTop

open Equiv Equiv.Perm
variable {n : ℕ}
open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Form V}

def word (B : Form V) (n : ℕ) : (Sites n → V) →ₘₗ[ℚ] ℚ :=
  MultilinearMap.mk' (product B) (add_at B) (scale_at B)

def volume (B : Form V) (n : ℕ) : V [⋀^Sites n]→ₗ[ℚ] ℚ :=
  (word B n).alternatization

theorem evaluated (B : Form V) (z : Sites n → V) :
    volume B n z = total B z := by
  unfold volume total
  rw [MultilinearMap.alternatization_apply]
  apply Finset.sum_congr rfl
  intro σ _
  change (↑(sign σ) : ℤ) • product B (z ∘ σ) = value B z σ
  rw [zsmul_eq_mul]
  rfl

theorem alternating (B : Form V) (z : Sites n → V) (τ : Perm (Sites n)) :
    volume B n (z ∘ τ) = signed τ * volume B n z := by
  rw [evaluated, evaluated, permuted]

theorem nonzero [FiniteDimensional ℚ V] (h : Skew B) (hn : 2*n ≤ finrank ℚ V) :
    volume B n ≠ 0 := by
  obtain ⟨z,_,hz⟩ := term_exists h hn
  intro hh
  apply hz
  rw [← evaluated, hh]
  rfl

end SkewTop
