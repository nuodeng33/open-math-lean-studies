import MAISO4Rates
import MAISO4Optimizer

/-! # Exact optimization and uniqueness of the leading-order problem -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

structure Regular (q K : ℝ) : Prop extends Regime q K where
  hi : 0 < iso q
  hr : 0 < rate q
  hd : 0 < beta q

theorem regular : ∃ K, ∀ᶠ q in small, Regular q K := by
  obtain ⟨K,hK⟩ := regimes
  refine ⟨K,?_⟩
  have he : 0 < Real.sqrt 2/8 := by positivity
  filter_upwards [hK,iso_rate.eventually (lt_mem_nhds (show 0 < (1:ℝ)/3 by norm_num)),
    rate_limit.eventually (lt_mem_nhds (show 0 < (2:ℝ)/3 by norm_num)),
    beta_limit.eventually (lt_mem_nhds he)] with q h hi hr hd
  have aux {a b : ℝ} (hb : 0 < b) (ha : 0 < a/b) : 0 < a := by
    simpa using (lt_div_iff₀ hb).mp ha
  exact ⟨h,aux h.hq hi,aux h.hq hr,aux (sq_pos_of_pos h.hq) hd⟩

variable {q K : ℝ}

theorem Regular.pos (h : Regular q K) : 0 < A q := h.bias.trans h.interior
theorem Regular.scale (h : Regular q K) : rho q ^ 2 = A q/2 :=
  Real.sq_sqrt (div_nonneg h.pos.le (by norm_num))
theorem Regular.radius (h : Regular q K) : 0 < rho q :=
  Real.sqrt_pos.mpr (by linarith [h.pos])
theorem Regular.kpos (h : Regular q K) : 0 < alpha q :=
  mul_pos h.hr (by linarith [h.pos])

theorem constrained_Q (h : Regular q K) {g t u b : ℝ} (hm : A q/2 ≤ mag g t ^ 2) :
    alpha q ≤ Q q g t u b ∧ (Q q g t u b ≤ alpha q →
      g = -rho q ∧ t = -rho q ∧ u = rho q*height q ∧ b=rho q*offset q) := by
  obtain ⟨hl,he⟩ := Q_opt h.hq h.hu h.hi g t u b
  have hi : alpha q ≤ mag g t^2*rate q := by
    rw [alpha,mul_comm]
    exact mul_le_mul_of_nonneg_right hm h.hr.le
  refine ⟨hi.trans hl,fun hx => ?_⟩
  obtain ⟨hp,hg,ht,hb,hu⟩ := he (le_antisymm (hx.trans hi) hl)
  have h₀ := le_antisymm (hl.trans hx) hi
  rw [alpha,mul_comm (rate q)] at h₀
  have hz := mul_right_cancel₀ h.hr.ne' h₀
  have hd : mag g t = rho q := by nlinarith only [hp,h.radius,h.scale,hz]
  rw [hd] at hg ht hu hb
  exact ⟨hg,ht,hu,hb⟩

theorem Q_scale {r : ℝ} (hr : 0 ≤ r) (q g t u b : ℝ) :
    Q q (r*g) (r*t) (r*u) (r*b) = r^2*Q q g t u b := by
  unfold Q off base
  rw [pos_scale hr]
  ring

theorem third_scale {r : ℝ} (hr : 0 ≤ r) (q g t u b : ℝ) :
    thirdTerm q (r*g) (r*t) (r*u) (r*b) = r^3*thirdTerm q g t u b := by
  unfold thirdTerm
  rw [neg_scale hr]
  ring

theorem winner_Q (h : Regular q K) :
    Q q (-rho q) (-rho q) (rho q*height q) (rho q*offset q) = alpha q := by
  have he := Q_scale h.radius.le q (-1) (-1) (height q) (offset q)
  rw [Q_winner,h.scale,mul_neg_one] at he
  exact he.trans (mul_comm _ _)

theorem winner_third (h : Regular q K) :
    thirdTerm q (-rho q) (-rho q) (rho q*height q) (rho q*offset q) +
      alpha q*(rho q*height q)=beta q := by
  have he := third_scale h.radius.le q (-1) (-1) (height q) (offset q)
  rw [mul_neg_one] at he
  rw [he,beta,alpha,←h.scale]
  ring

#print axioms regular
#print axioms constrained_Q
#print axioms winner_Q
#print axioms winner_third

end
end MAIS.O4.Endpoint
