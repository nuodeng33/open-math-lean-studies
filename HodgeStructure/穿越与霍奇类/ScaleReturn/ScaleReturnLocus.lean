import ScaleReturnSeries

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

open Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

def Narrow (μ : Measure Ω) (bad : ℕ → Set Ω) :=
  ∃ (a : ℕ) (C D : ℝ), ∀ᶠ m : ℕ in atTop, ∃ (n : ℕ) (V : Fin n → Set Ω),
    bad m ⊆ ⋃ i, V i ∧
    (n:ℝ) ≤ Real.exp (C * ((m:ℝ)+2)^a + D * magnify a m) ∧
    ∀ i, μ.real (V i) ≤ Real.exp (-(D+1) * magnify a m)

theorem zero_budget_locus {cost : Ω → ℝ → ℝ} (hc : ∀ x R, 0 ≤ cost x R)
    {C : ℝ} (hp : 0 < C) {a : ℕ} {bad : ℕ → Set Ω} (hb : Narrow μ bad)
    (he : ∀ᶠ m : ℕ in atTop, ∀ x R, reach C a m ≤ R → cost x R ≤ m → x ∈ bad m) :
    μ {x | Slow (cost x)} = 0 := by
  obtain ⟨_,_,_,h⟩ := hb
  exact null_slow hc hp bad (summable_cover bad h) he

end ScaleReturn
