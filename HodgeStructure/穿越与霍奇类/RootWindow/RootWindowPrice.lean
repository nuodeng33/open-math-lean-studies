import RootWindowSelect

namespace RootWindow

open Finset
open scoped Classical

variable {A : Type*} [AddCommGroup A]

theorem support_price (P : ℕ → AddSubgroup A) (deg : A →+ ℤ)
    {c : ℕ} (start : ∃ x ∈ P 0, deg x = 1)
    (step : ∀ i < c, ∀ x ∈ P i, ∃ y ∈ P (i+1), deg y = 2*deg x)
    (terminal : ∀ x ∈ P c, (3:ℤ) ∣ deg x) :
    ∃ degree : ℕ, 3 ∣ degree ∧ degree = 2^c := by
  obtain ⟨x,hx,h⟩ := iterated_step P deg start step
  have he := terminal x hx
  rw [h] at he
  exact ⟨_,by exact_mod_cast he,rfl⟩

end RootWindow
