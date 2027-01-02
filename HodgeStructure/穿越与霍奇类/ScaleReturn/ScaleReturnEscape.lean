import ScaleReturnTiny

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

open Filter

theorem cost_escape {cost : ℝ → ℝ} (hc : ∀ R, 0 ≤ cost R) {C : ℝ} (hp : 0 < C)
    {a : ℕ} (he : ∀ᶠ m : ℕ in atTop, ∀ R, reach C a m ≤ R → (m:ℝ) < cost R) :
    ¬ Slow cost := by
  intro hs
  obtain ⟨M,hM⟩ := eventually_atTop.1 he
  obtain ⟨m,hm,R,_,hR,hl⟩ := slow_witness hc hs hp a M 0
  exact (hM m hm R hR).not_ge hl

theorem cost_forces {cost : ℝ → ℝ} (hc : ∀ R, 0 ≤ cost R)
    {C : ℝ} (hp : 0 < C) {a : ℕ}
    {Property : Prop}
    (he : ∀ᶠ m : ℕ in atTop, ∀ R, reach C a m ≤ R → cost R ≤ m → Property)
    (hs : Slow cost) : Property := by
  by_contra hn
  apply cost_escape hc hp (a := a) _ hs
  filter_upwards [he] with m hm
  exact fun R hr => lt_of_not_ge fun hl => hn (hm R hr hl)

end ScaleReturn
