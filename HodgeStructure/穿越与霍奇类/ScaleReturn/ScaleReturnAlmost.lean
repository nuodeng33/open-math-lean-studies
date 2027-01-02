import ScaleReturnEscape

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

open Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem escape_nearly_everywhere {cost : Ω → ℝ → ℝ} (hc : ∀ x R, 0 ≤ cost x R)
    {C : ℝ} (hp : 0 < C) {a : ℕ} (bad : ℕ → Set Ω) (hb : (∑' m, μ (bad m)) ≠ ∞)
    (he : ∀ᶠ m : ℕ in atTop, ∀ x R, reach C a m ≤ R → cost x R ≤ m → x ∈ bad m) :
    ∀ᵐ x ∂μ, ¬ Slow (cost x) := by
  filter_upwards [ae_eventually_notMem hb] with x hx
  apply cost_escape (hc x) hp (a := a)
  filter_upwards [hx, he] with m hm hel
  exact fun R hr => lt_of_not_ge fun hl => hm (hel x R hr hl)

theorem null_slow {cost : Ω → ℝ → ℝ} (hc : ∀ x R, 0 ≤ cost x R)
    {C : ℝ} (hp : 0 < C) {a : ℕ} (bad : ℕ → Set Ω) (hb : (∑' m, μ (bad m)) ≠ ∞)
    (he : ∀ᶠ m : ℕ in atTop, ∀ x R, reach C a m ≤ R → cost x R ≤ m → x ∈ bad m) :
    μ {x | Slow (cost x)} = 0 := by
  have h := escape_nearly_everywhere hc hp bad hb he
  rw [ae_iff] at h
  simpa using h

end ScaleReturn
