import KSFinalSlCubic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace KSFinal
namespace SupportLimit

open Finset

variable {X V F : Type*} [AddCommGroup F] [Module ℚ F]

/-- Every low support gives one product support. Conversely every
high incidence kernel produces a low support covering all its
coefficients simultaneously, at no larger degree. -/
structure Comparison (X V F : Type*) [AddCommGroup F] [Module ℚ F] where
  dimLow : X → ℕ
  dimHigh : V → ℕ
  supported : X → Submodule ℚ F
  coeff : V → Submodule ℚ F
  product : ∀ x, ∃ v, dimHigh v = dimLow x ∧ supported x ≤ coeff v
  project : ∀ v, ∃ x, dimLow x ≤ dimHigh v ∧ coeff v ≤ supported x

namespace Comparison

variable (c : Comparison X V F)

theorem all (r : ℕ) (L : Submodule ℚ F) :
    (∃ v, c.dimHigh v ≤ r ∧ L ≤ c.coeff v) ↔
    (∃ x, c.dimLow x ≤ r ∧ L ≤ c.supported x) := by
  constructor
  · rintro ⟨v,h,t⟩
    obtain ⟨x,e,p⟩ := c.project v
    exact ⟨x,e.trans h,t.trans p⟩
  rintro ⟨x,h,t⟩
  obtain ⟨v,e,p⟩ := c.product x
  exact ⟨v,e.trans_le h,t.trans p⟩

theorem rank [FiniteDimensional ℚ F]
    (h : ∀ x, Module.finrank ℚ (c.supported x) ≤ c.dimLow x) (v : V) :
    Module.finrank ℚ (c.coeff v) ≤ c.dimHigh v := by
  obtain ⟨x,d,p⟩ := c.project v
  exact (Submodule.finrank_mono p).trans ((h x).trans d)

theorem saturated [FiniteDimensional ℚ F]
    (h : ∀ x, Module.finrank ℚ (c.supported x) ≤ c.dimLow x)
    {v : V} (tight : Module.finrank ℚ (c.coeff v) = c.dimHigh v) :
    ∃ x, c.dimLow x = c.dimHigh v ∧ c.coeff v = c.supported x := by
  obtain ⟨x,d,p⟩ := c.project v
  have a := Submodule.finrank_mono p
  have b := h x
  exact ⟨x,by omega,Submodule.eq_of_le_of_finrank_eq p (by omega)⟩

end Comparison

end SupportLimit
end KSFinal
