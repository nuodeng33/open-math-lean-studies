import ScaleReturnJump

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem two_scales {m : ℕ} (a : Ω → ℕ → ℕ) (bad : Fin (m+2) → Set Ω)
    (hmono : ∀ x, Monotone (a x))
    (hint : Integrable (fun x => (a x (m+1) : ℝ)) μ)
    (havg : (∫ x, (a x (m+1) : ℝ) ∂μ) ≤ (m : ℝ) + 1/2)
    (hbad : ∀ i, μ.real (bad i) < 1 / (2 * (m + 1 : ℝ) * (m + 2))) :
    ∃ x, (∀ i, x ∉ bad i) ∧ ∃ j ≤ m, a x j = a x (j+1) ∧ a x j ≤ m := by
  obtain ⟨x,hx,hh⟩ := shared_projection (fun x => a x (m+1)) bad hint havg hbad
  exact ⟨x,hh,also_below (hmono x) hx⟩

theorem signed_plateau (a b : ℕ → ℕ) (ha : Monotone a) (hb : Monotone b)
    {j : ℕ} (he : a j + b j = a (j+1) + b (j+1)) :
    a j = a (j+1) ∧ b j = b (j+1) := by
  have h1 := ha (show j ≤ j + 1 by omega)
  have h2 := hb (show j ≤ j + 1 by omega)
  omega

end ScaleReturn
