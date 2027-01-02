import ScaleReturnFamily

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

variable {I : Type*}

theorem all_tests (cost : I → ℝ → ℝ) (hc : ∀ i R, 0 ≤ cost i R)
    (hs : ∀ i, Slow (cost i)) {target : Prop} (P : PatchData cost target) :
    target := by
  let _ := P.algebra
  let _ := P.prob
  have h : {x | Slow (cost (P.family x))} = Set.univ := by
    ext x
    exact iff_of_true (hs (P.family x)) (mem_univ x)
  have hn : P.measure {x | Slow (cost (P.family x))} ≠ 0 := by
    rw [h,measure_univ]
    exact one_ne_zero
  exact patch cost hc P.family target hn P.positive P.cover P.obstruction

theorem universal_test (cost : I → ℝ → ℝ) (realized : I → Prop) (hc : ∀ i R, 0 ≤ cost i R)
    (upper : ∀ i, realized i → ∃ D, ∀ R, cost i R ≤ D)
    (data : ∀ i, ¬realized i → Nonempty (PatchData cost (realized i))) :
    (∀ i, realized i) ↔ ∀ i, Slow (cost i) := by
  constructor
  · intro h i
    obtain ⟨D,hu⟩ := upper i (h i)
    exact bounded_slow (hc i) hu
  · intro h i
    by_contra hn
    obtain ⟨p⟩ := data i hn
    exact hn (all_tests cost hc h p)

end ScaleReturn
