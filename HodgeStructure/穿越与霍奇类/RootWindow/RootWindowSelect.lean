import RootWindowUpper

namespace RootWindow

open Finset
open scoped Classical

variable {A : Type*} [AddCommGroup A]

/-- An integral system of supported classes in an ambient graded Chow group,
    admitting the required degree-two step. Supports need only be additive. -/
theorem iterated_step (P : ℕ → AddSubgroup A) (deg : A →+ ℤ)
    {c : ℕ} (start : ∃ x ∈ P 0, deg x = 1)
    (step : ∀ i < c, ∀ x ∈ P i, ∃ y ∈ P (i+1), deg y = 2*deg x) :
    ∃ x ∈ P c, deg x = (2:ℤ)^c := by
  induction c with
  | zero => simpa using start
  | succ c ih =>
    obtain ⟨x,hx,h⟩ := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    obtain ⟨y,hy,e⟩ := step c (Nat.lt_succ_self _) x hx
    exact ⟨y,hy,by rw [e,h,pow_succ']⟩

end RootWindow
