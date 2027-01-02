import ScaleReturnGap

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

open Filter

structure ReturnFamily {I : Type*} (cost : I → ℝ → ℝ) (target : Prop)
    (W : Type*) where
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
  degree : W → ℕ
  recognizes : ℕ → space → W → Prop
  levels : ∀ᶠ m : ℕ in atTop, ∀ x R, reach C a m ≤ R → cost (family x) R ≤ m →
    Nonempty (Level m R W degree (recognizes m x))
  lower_dimension : ¬target → ∀ᶠ m : ℕ in atTop, ∀ x w, recognizes m x w → degree w ≤ m → x ∈ bad m

theorem reduce_family {I W : Type*} {cost : I → ℝ → ℝ} {target : Prop}
    (P : ReturnFamily cost target W) : Nonempty (PatchData cost target) := by
  refine ⟨⟨P.space,P.algebra,P.measure,P.prob,P.family,P.a,P.C,P.positive,P.bad,P.cover,?_⟩⟩
  intro h
  filter_upwards [P.levels,P.lower_dimension h] with m hm he
  intro x R hR hl
  obtain ⟨Q⟩ := hm x R hR hl
  obtain ⟨w,hw,hc⟩ := get_witness Q
  exact he x w hw hc

end ScaleReturn
