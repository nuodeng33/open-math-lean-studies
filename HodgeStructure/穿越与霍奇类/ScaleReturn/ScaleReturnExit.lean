import ScaleReturnQuantify

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

open Filter

theorem through_levels {I W : Type*} (cost : I → ℝ → ℝ) (realized : I → Prop)
    (hc : ∀ i R, 0 ≤ cost i R) (upper : ∀ i, realized i → ∃ D, ∀ R, cost i R ≤ D)
    (data : ∀ i, ¬realized i → Nonempty (ReturnFamily cost (realized i) W)) :
    (∀ i, realized i) ↔ ∀ i, Slow (cost i) := by
  apply universal_test cost realized hc upper
  intro i hn
  obtain ⟨P⟩ := data i hn
  exact reduce_family P

theorem one_patch {I W : Type*} {cost : I → ℝ → ℝ} {target : Prop}
    (P : ReturnFamily cost target W) (hc : ∀ i R, 0 ≤ cost i R)
    (hot : (let _ := P.algebra; P.measure {x | Slow (cost (P.family x))} ≠ 0)) : target := by
  let _ := P.algebra
  let _ := P.prob
  apply patch cost hc P.family target hot P.positive P.cover
  intro h
  filter_upwards [P.levels,P.lower_dimension h] with m hm he
  intro x R hR hl
  obtain ⟨Q⟩ := hm x R hR hl
  obtain ⟨w,hw,hd⟩ := get_witness Q
  exact he x w hw hd

end ScaleReturn
