import ScaleReturnInteger

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

open Filter Topology

theorem missing_limit {cost : ℝ → ℝ} {can : ℕ → Prop}
    (h : Returns cost can) (hn : ∀ m, ¬can m) :
    Tendsto cost atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  obtain ⟨m,hm⟩ := exists_nat_gt a
  obtain ⟨r,hr⟩ := eventual_floor h (hn m) (η := 1) (by norm_num)
  exact eventually_atTop.2 ⟨r,fun R hR => by linarith [hr R hR]⟩

theorem finite_limit {cost : ℝ → ℝ} {can : ℕ → Prop}
    (h : Returns cost can) {m : ℕ} (hn : ¬can m)
    (hu : ∀ R, cost R ≤ m + 1) :
    Tendsto cost atTop (𝓝 ((m:ℝ) + 1)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨r,hr⟩ := eventual_floor h hn (sub_pos.mpr ha)
    exact eventually_atTop.2 ⟨r,fun R hR => by linarith [hr R hR]⟩
  · exact fun b hb => Eventually.of_forall (fun R => (hu R).trans_lt hb)

end ScaleReturn
