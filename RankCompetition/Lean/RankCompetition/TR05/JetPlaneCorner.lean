module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases

/-!
A quadratic estimate for the number of available cells. In each of the two short sides the slack is concave.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.MaxAxis

def slack (a b c : ℤ) : ℤ :=
  a*b*(c*c-2*c-a-b+3)-(a+b+2*c-3)*(a+b-2)*(c-1)

theorem segment {a b c : ℤ} (ha : 4 ≤ a) (ha' : a ≤ c) (hb : 4 ≤ b) (hc : 16 ≤ c)
    (hl : 0 ≤ slack 4 b c) (hr : 0 ≤ slack c b c) : 0 ≤ slack a b c := by
  have hx : (c-4)*slack a b c =
      (c-a)*slack 4 b c + (a-4)*slack c b c + (a-4)*(c-a)*(c-4)*(b+c-1) := by
    unfold slack
    ring
  apply nonneg_of_mul_nonneg_right _ (by omega : 0 < c-4)
  rw [hx]
  exact add_nonneg (add_nonneg (mul_nonneg (by omega) hl) (mul_nonneg (by omega) hr))
    (mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) (by omega))

theorem swap_slack (a b c : ℤ) : slack a b c = slack b a c := by
  unfold slack;ring

set_option maxHeartbeats 600000 in
theorem corners {a b c : ℤ} (ha : 4 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : 16 ≤ c) :
    0 ≤ slack a b c := by
  have hcc : 0 ≤ slack 4 4 c ∧ 0 ≤ slack 4 c c ∧ 0 ≤ slack c c c := by
    obtain ⟨x,hx,rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ c = x + 16 := ⟨c-16,by omega,by omega⟩
    have h₂ := mul_nonneg hx hx
    have h₃ := mul_nonneg h₂ hx
    have h₄ := mul_nonneg h₃ hx
    unfold slack
    refine ⟨?_,?_,?_⟩ <;> linarith only [hx,h₂,h₃,h₄]
  apply segment ha (hab.trans hbc) (ha.trans hab) hc
  · rw [swap_slack]
    exact segment (ha.trans hab) hbc le_rfl hc hcc.1 ((swap_slack _ _ _) ▸ hcc.2.1)
  rw [swap_slack]
  exact segment (ha.trans hab) hbc (by omega) hc hcc.2.1 hcc.2.2

end RankCompetition.TR05.Jet.MaxAxis
