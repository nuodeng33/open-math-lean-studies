import ScaleReturnLocus

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

open Filter

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem patch (cost : I → ℝ → ℝ) (hc : ∀ i R, 0 ≤ cost i R)
    (family : Ω → I) (target : Prop) (hot : μ {x | Slow (cost (family x))} ≠ 0)
    {C : ℝ} (hp : 0 < C) {a : ℕ} {bad : ℕ → Set Ω} (hb : Narrow μ bad)
    (he : ¬target → ∀ᶠ m : ℕ in atTop, ∀ x R,
      reach C a m ≤ R → cost (family x) R ≤ m → x ∈ bad m) :
    target := by
  by_contra hn
  exact hot (zero_budget_locus (cost := fun x => cost (family x))
    (fun x => hc (family x)) hp hb (he hn))

structure PatchData (cost : I → ℝ → ℝ) (target : Prop) where
  space : Type
  algebra : MeasurableSpace space
  measure : @Measure space algebra
  prob : @IsProbabilityMeasure space algebra measure
  family : space → I
  a : ℕ
  C : ℝ
  positive : 0 < C
  bad : ℕ → Set space
  cover : @Narrow space algebra measure bad
  obstruction : ¬target → ∀ᶠ m : ℕ in atTop, ∀ x R,
    reach C a m ≤ R → cost (family x) R ≤ m → x ∈ bad m

end ScaleReturn
