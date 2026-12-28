module

public import Variations.Scales

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open ReverseBounds SecondTerm AlgebraicBoundary Filter
open scoped Topology

/-- The constant c₀ of ROBUST-GROWTH, with logarithms to base two. -/
def constant : ℝ := 1/(16*slope)

lemma positive : 0 < constant := by
  have := slope_pos
  unfold constant
  positivity

variable {m r b : ℕ} {c : ℝ}

theorem quantitative (hm : 0 < m) (hp : 0 < T m) (h : IndependentPoint b m r) :
    (m:ℝ)^2 ≤ (16*((m:ℝ)^2-r)+84*m)*(slope*T m+60) := by
  obtain ⟨n,hn,D,c,led,pay⟩ := h.ledger
  have hr : r ≤ totalCost m := by
    have le := Nat.pow_le_pow_left hn 2
    unfold totalCost
    omega
  have fit := finite_bound h (start_large hm hr) (enough_pairs hm)
  have he : (m:ℝ)^2 ≤ (16*((totalCost m:ℝ)-r)+4*m)*
      (factor (startCount m) (pairCount m) : ℝ) := by
    rw [←Nat.cast_sub hr]
    exact_mod_cast fit
  have first : 0 ≤ 16*((totalCost m:ℝ)-r)+4*m := by
    have pos : 0 ≤ (totalCost m:ℝ)-r := sub_nonneg.mpr (by exact_mod_cast hr)
    positivity
  have le : 16*((totalCost m:ℝ)-r)+4*m ≤ 16*((m:ℝ)^2-r)+84*m := by
    rw [cost_real]
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith only [h₁]
  exact he.trans (mul_le_mul le (factor_bound hp) (by positivity) (first.trans le))

theorem normalized (hm : 0 < m) (hp : 0 < T m) (h : IndependentPoint b m r)
    (near : (m:ℝ)^2-c*(m:ℝ)^2/T m ≤ r) :
    1 ≤ (16*c+84*(T m/m))*(slope+60/T m) := by
  have hs := slope_pos
  have he := quantitative hm hp h
  have le : (m:ℝ)^2 ≤ (16*(c*(m:ℝ)^2/T m)+84*m)*(slope*T m+60) :=
    he.trans (mul_le_mul_of_nonneg_right (by linarith only [near]) (by positivity))
  have pos : 0 < (m:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ (pow_pos pos 2)
  rw [one_mul]
  refine le.trans_eq ?_
  field_simp

theorem independent_upper (hc : c < constant) :
    ∀ᶠ m : ℕ in atTop, ∀ b r : ℕ, IndependentPoint b m r →
      (r:ℝ) < (m:ℝ)^2-c*(m:ℝ)^2/T m := by
  have hs := slope_pos
  have lt : 16*c*slope < 1 := by
    rw [constant,lt_div_iff₀ (by positivity)] at hc
    linarith only [hc]
  have small : Tendsto (fun m : ℕ => T m / m) atTop (𝓝 0) := by
    simpa using BudgetAsymptotics.Segment.negligible_power 1
  have inv : Tendsto (fun m : ℕ => 60 / T m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop T_atTop
  have lim := ((small.const_mul 84).const_add (16*c)).mul (inv.const_add slope)
  simp only [mul_zero,add_zero] at lim
  filter_upwards [eventually_gt_atTop 0,T_atTop.eventually (eventually_gt_atTop 0),
    lim.eventually (gt_mem_nhds lt)] with m hm hp bad
  intro b r h
  by_contra! near
  exact bad.not_ge (normalized hm hp h near)

theorem obstruction (hc : c < constant) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, (m:ℝ)^2-c*(m:ℝ)^2/T m ≤ r →
      ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
        ∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0 := by
  filter_upwards [independent_upper hc] with m h
  intro r high
  by_contra! rel
  apply high.not_gt
  apply h (2^m) r
  apply point_of_noIdentity
  intro q van
  by_contra ne
  obtain ⟨v,hv,bad⟩ := rel q ne
  exact bad (van _ hv)

theorem deficit_lower (hc : c < constant) :
    ∀ᶠ m : ℕ in atTop, c*(m:ℝ)^2/T m < (m:ℝ)^2-D m ∧
      c*(m:ℝ)^2/T m < deficit m := by
  filter_upwards [independent_upper hc] with m h
  have top := h _ _ (point_at_D m)
  have le : (d m:ℝ) ≤ D m := by exact_mod_cast d_le_D m
  unfold deficit
  constructor <;> linarith only [top,le]

end
end MultiplicationBudget.Variations
